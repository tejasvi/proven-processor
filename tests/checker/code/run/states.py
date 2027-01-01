"""Initial states as the harness writes them, as the author's code writes them, and as they stand in the model after a tool call, for several machine states;
written as sparse text for the Lean check of `Loaded`.

usage: python3 states.py HARNESS_DIR AUTHOR_DIR MODEL_DIR OUT_DIR"""
import os, random, sys
import numpy as np
harness, author, model, out = sys.argv[1:5]
sys.path.insert(0, harness), sys.path.insert(0, author)
import emu, rvhost
os.makedirs(out, exist_ok=True)


def dump(name, S, env):
    """S: 11 x 32 x 128 x 128 numbers; env: dict anchor, n, regs, rom (predecoded), ram, drom, text (word lists)"""
    with open(f"{out}/{name}.txt", "w") as f:
        f.write(f"P {name} {env['anchor']} {env['n']} 0\nG {' '.join(str(int(v)) for v in env['regs'])}\n")
        for k, c in (("rom", "C"), ("ram", "M"), ("drom", "D"), ("text", "Q")):
            for i in np.nonzero(np.asarray(env[k]))[0]:
                f.write(f"{c} {i} {int(env[k][i])}\n")
        S = np.asarray(S, dtype=np.float64)
        for L, h, r, c in zip(*np.nonzero(S)):
            v = S[L, h, r, c]
            m, e = np.frexp(v)
            m, e = int(m * 2 ** 53), int(e) - 53
            assert m > 0 and float(m) * 2.0 ** e == v
            while m % 2 == 0:
                m, e = m // 2, e + 1
            f.write(f"Z {2 * L + 1} {h // 2} {h % 2} {r} {c} {m} {e}\n")
        f.write("E\n")
    print(name, "non-zero state numbers", int((S != 0).sum()), flush=True)


rng = np.random.default_rng(3)
pr = random.Random(3)


def program(kind):
    raw = {}
    if kind != "empty":
        for i in range(3000):
            raw[pr.randrange(65536)] = emu.asm(pr.choice(list(emu.F3I)), pr.randrange(32), pr.randrange(32), pr.randrange(-2048, 2048))
    rom = np.zeros(65536, dtype=np.int64)
    for i, w in raw.items():
        rom[i] = emu.packed(w, 0x40000 + 4 * i)
    if kind == "full":
        ram, drom = rng.integers(0, 1 << 32, 8192), rng.integers(0, 1 << 32, 32768)
        ram[rng.random(8192) < 0.2] = 0
        regs = [0] + [int(v) for v in rng.integers(0, 1 << 32, 31)]
    elif kind == "sparse":
        ram, drom = np.zeros(8192, dtype=np.int64), np.zeros(32768, dtype=np.int64)
        ram[rng.integers(0, 8192, 40)] = rng.integers(1, 1 << 32, 40)
        drom[rng.integers(0, 32768, 40)] = rng.integers(1, 1 << 32, 40)
        regs = [0] * 32
        regs[2] = 0x8000
    else:
        ram, drom, regs = np.zeros(8192, dtype=np.int64), np.zeros(32768, dtype=np.int64), [0] * 32
    return raw, rom, ram, drom, regs


cases = {}
for name, kind, anchor in (("full", "full", 43210), ("sparse", "sparse", 0), ("empty", "empty", 65535)):
    raw, rom, ram, drom, regs = program(kind)
    env = dict(anchor=anchor, n=0, regs=regs, rom=rom, ram=ram, drom=drom, text=np.zeros(512, dtype=np.int64))
    cases[name] = (raw, env)
    dump(f"harness_{name}", np.stack([rvhost.initial_states(regs, ram, rom, drom, anchor)[L] for L in range(11)]), env)

# the author's snapshot, written as hf.inject writes it: every head zeroed, then its rows
from chipformer.rv import bridge as BR, core, ref
from chipformer.q35.ir import Head, Target
T = BR.Text(f"{model}/tokenizer.json")
import json
tc = json.load(open(f"{model}/config.json"))
c = core.build(Target(tc["linear_num_key_heads"], tc["linear_num_value_heads"], tc["intermediate_size"]), T)


def author_states(raw, env, n):
    m = ref.Machine([raw.get(i, 0) for i in range(65536)], [int(v) for v in env["ram"]], [int(v) for v in env["regs"]], env["anchor"], n=n,
                    drom=np.asarray(env["drom"], dtype="<u4").tobytes())
    core.snapshot(c, m)
    S = np.zeros((11, 32, 128, 128))
    for L in range(c.n_layers()):
        heads = [x for x in c.nodes if isinstance(x, Head) and x.level == 2 * L + 1]
        for j, node in enumerate(heads):
            init = node.init or []
            for x in range(len(node.vheads())):
                for row, vec in (init[x] if x < len(init) else {}).items():
                    S[L, 2 * j + x, row] = vec
    return S


keep = {}
for name, n in (("full", 0), ("full", 5), ("sparse", 62), ("empty", 63)):
    raw, env = cases[name]
    S = author_states(raw, env, n)
    keep[name, n] = S
    dump(f"author_{name}_n{n}", S, dict(env, n=n))
    if n == 0:
        H = np.stack([rvhost.initial_states(env["regs"], env["ram"], env["rom"], env["drom"], env["anchor"])[L] for L in range(11)])
        d = np.argwhere(H != S)
        print("harness against author's snapshot,", name, ": numbers that differ", len(d), d[:5].tolist(), "of", H.size)

# the chat flow in the real model: some text, the author's snapshot, then a tool call, and the states in front of the start token
if len(sys.argv) > 5:
    import torch
    from real11 import Real
    R = Real(model)
    text = [198, 27, 1628, 28, 33, 91, 17, 9]
    long = [pr.randrange(300, 90000) for _ in range(90)]
    for tag, body in (("short", text), ("long", long), ("none", [])):
        raw, env = cases["full"]
        ca = R.cache()
        ids = [9707, 11, 1879]                                       # ordinary text before
        for t in ids:
            R.step(torch.tensor([t]), ca)
        R.write(ca, 0, keep["full", 0])
        for t in [248058, *body, 248059]:
            nxt = R.step(torch.tensor([t]), ca)
        print("chat", tag, "answer to the closing tag", int(nxt) - 248320, "= start token", emu.BASE["GO"])
        words = np.zeros(512, dtype=np.int64)
        for i, q in enumerate(body[:80]):
            words[4 * (i + 1):4 * (i + 1) + 4] = np.frombuffer(T.row_bytes(q), dtype="<u4")
        if len(body) > 80:                                          # the last row is written again and again
            words[320:324] = np.frombuffer(T.row_bytes(body[-1]), dtype="<u4")
        dump(f"chat_{tag}", R.states(ca), dict(env, text=words))
