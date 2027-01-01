"""States that are really written, against the structure `Written` of proofs/src/Chip/Written.lean, field by field and row by row (loader_rows.written).

usage: loader_check.py host  OUT.json PROCESSES GENERATOR_DIR MODEL_DIR ELF_DIR RANDOM_STATES
           the public host code (core.snapshot, then hf.inject into the layers' recurrent states): random machines and compiled programs after some steps
       loader_check.py call  OUT.json PROCESSES GENERATOR_DIR MODEL_DIR ELF_DIR STATES CIRCUIT_CODE_DIR CIRCUIT.npz
           the same, then the tokens of a tool call pass through the published layers in exact arithmetic (../../circuit); looked at in front of the start token
       loader_check.py runs  OUT.json PROCESSES REALRUN_DIR PROGRAMS.jsonl ...
           the states from which the runs of the published model started (../../runs)
In each state single numbers are changed as a control: `Written` must then fail.
"""
import glob
import hashlib
import json
import multiprocessing as mp
import os
import random
import sys
import types

import numpy as np

mode, out, procs, *arg = sys.argv[1:]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import loader_rows as LR  # noqa: E402

G = {}
CONTROLS = 3
OPEN, CLOSE = 248058, 248059  # the tags of a tool call
CALLS = ["17*23", "(1234567890123456789+1)/7", "2**100", "sqrt(2)", "0.1+0.2", " -5 % 3 ", "99999999999999999999*99999999999999999999", "1" * 90, "1/0", "ü+1"]

# every row that Written speaks about: (l, j, x, first row, end)
ASKED = [(1, 0, 0, 0, 128), (1, 1, 0, 0, 2), (1, 4, 0, 0, 128), (1, 5, 0, 0, 128), (3, 0, 0, 0, 1)] + [(9, j, 0, 0, 128) for j in range(3)]
ASKED += [(l, j, x, 0, 128) for l in (5, 7, 13, 15, 17) for j in range(16) for x in range(2)] + [(9, j, x, 0, 128) for j in range(3, 7) for x in range(2)]
ASKED += [(11, j, x, 0, 128) for j in range(8) for x in range(2)] + [(19, 0, x, 0, 128) for x in range(2)]
# the tables that the circuit has: these, and two counters that the start token resets; the other value heads have no output weights, the host leaves them alone
USED = np.zeros((11, 32, 1, 1), bool)
for l, j, x, *_ in ASKED + [(1, 2, 0), (1, 3, 0)]:
    USED[(l - 1) // 2, 2 * j + x] = True


def look(S, content, seed):
    """the fields of Written for the states S, and the controls: how many changes of one number were noticed"""
    res = LR.written(S, *content)
    r = random.Random(f"control {seed}")
    found = 0
    for _ in range(CONTROLS):
        l, j, x, a, b = r.choice(ASKED)
        i = ((l - 1) // 2, 2 * j + x, r.randrange(a, b), r.randrange(128))
        old = S[i]
        S[i] = old + 5
        new = LR.written(S, *content)
        found += sum(v[1] for v in new.values()) == sum(v[1] for v in res.values()) + 1
        S[i] = old
    return res, found


def setup():
    if mode == "runs":
        sys.path.insert(0, arg[0])
        return
    sys.path.insert(0, arg[0])
    import torch
    from chipformer.q35.ir import Target
    from chipformer.rv import bridge, core

    torch.set_num_threads(1)
    G["c"] = core.build(Target(16, 32, 9216), bridge.Text(f"{arg[1]}/tokenizer.json"))
    if mode == "call":
        sys.path.insert(0, arg[4])
        from exact import Circuit, Exact
        from stfile import Checkpoint
        from tokenizers import Tokenizer

        G["ev"] = Exact(Circuit(arg[5]))
        G["emb"] = Checkpoint(arg[1]).raw("model.embed_tokens.weight")
        G["tok"] = Tokenizer.from_file(f"{arg[1]}/tokenizer.json")
        G["bytes"] = LR.token_bytes(f"{arg[1]}/tokenizer.json")


def special(r):
    return r.choice([0, 1, 0xFFFFFFFF, 1 << 31, (1 << 31) - 1, 1 << r.randrange(32), r.getrandbits(32), r.getrandbits(32) >> r.randrange(32), (1 << r.randrange(32)) - 1])


def machine(kind, seed):
    """a machine of the public reference code: random content, or a compiled program after some steps"""
    from chipformer.rv import elf, ref

    r = random.Random(f"{kind} {seed}")
    if kind == "random":
        zero = r.choice([0, 0.3, 0.9, 1])
        n = r.choice([0, 1, 62, 63, r.randrange(64)])
        m = ref.Machine([0 if r.random() < zero / 2 else r.getrandbits(32) for _ in range(65536)], [0 if r.random() < zero else special(r) for _ in range(8192)],
                        [0] + [special(r) for _ in range(31)], r.choice([0, 65535 - n, r.randrange(65536 - n)]), n=n, drom=r.randbytes(4 * r.choice([0, 5, 32768, 32768])))
        m.bn = [[r.randrange(10) for _ in range(128)] for _ in range(8)]
        return m
    m = ref.Machine.from_program(elf.program(f"{arg[2]}/{seed.split(':')[0]}"))
    for _ in range(r.choice([0, 1, 63, 64, r.randrange(2000), r.randrange(20000)])):
        if m.halted:
            break
        m.record()
    return m


def host_states(m, job):
    """what the public host code leaves in the layers' recurrent states, full of other numbers before; and the content for `written`"""
    import torch
    from chipformer.rv import core, hf, ref

    core.snapshot(G["c"], m)
    kind = torch.float32 if hashlib.sha256(str(job).encode()).digest()[0] % 2 else torch.bfloat16
    lay = [types.SimpleNamespace(recurrent_states=[torch.full((1, 32, 128, 128), 77.0, dtype=kind)]) for _ in range(12)]
    hf.inject(G["c"], types.SimpleNamespace(layers=lay))
    S = np.stack([x.recurrent_states[0][0].double().numpy() for x in lay[:11]])
    rom = np.array([ref.rom_word(w, 0x40000 + 4 * i) if w else 0 for i, w in enumerate(m.rom)], dtype=np.int64)
    drom = np.frombuffer(m.drom.ljust(4 * 32768, b"\0"), dtype="<u4").astype(np.int64)
    return S, [rom, drom, np.zeros(512, np.int64), list(m.x), np.array(m.ram, dtype=np.int64), m.anchor, m.n]


def one(job):
    if not G and mode != "runs":
        setup()
    if mode == "runs":
        import rvhost as R
        from run_common import memories, raw_rom, states_of

        p = json.loads(job)
        S = states_of(p)
        S = np.stack([np.asarray(S[L], dtype=np.float64) for L in range(11)])
        rom = np.zeros(65536, np.int64)
        for i, w in raw_rom(p).items():
            rom[i] = R.rom_word(w, 0x40000 + 4 * i)
        ram, drom = memories(p)
        n = p.get("n", 0)
        res, found = look(S, [rom, drom, np.zeros(512, np.int64), p["regs"], ram, (p["pc"] - 0x40000 >> 2) - n, n], p["name"])
        return dict(kind="a run of the published model", rows=res, found=found)
    kind, seed = job
    S, content = host_states(machine(kind, seed), job)
    extra = {}
    if mode == "call":
        r = random.Random(f"call {job}")
        ev, emb = G["ev"], G["emb"]
        plain = lambda k: [r.randrange(248040) for _ in range(k)]
        inside = lambda: G["tok"].encode("\n<function=calc>\n<parameter=expression>\n" + r.choice(CALLS) + "\n</parameter>\n</function>\n").ids if r.random() < 0.3 else \
            plain(r.choice([0, 1, 2, 5, 17, 40, 79, 80, 81, 100]))
        before = plain(r.randrange(1, 6)) + ([OPEN] + plain(r.randrange(8)) if r.random() < 0.3 else []) + plain(3)
        calls = r.choice([0, 1, 1, 1, 2])
        after, last = plain(r.randrange(4)), []
        for k in range(calls):
            last = inside()
            after += [OPEN] + last + ([CLOSE] + plain(r.randrange(4)) if k + 1 < calls else [])
        after += [CLOSE]
        text = bytearray(4 * 512)
        for i, t in enumerate(last):  # the i-th token in between fills row i, from the 80th on row 80
            a = 16 * min(i + 1, 80)
            text[a:a + 16] = G["bytes"][t]
        content[2] = np.frombuffer(bytes(text), dtype="<u4").astype(np.int64)
        ev.reset()
        ev.run(np.asarray(emb[before]))
        ev.set_states({L: np.where(USED[L], S[L], 0.0) for L in range(11)})
        ev.run(np.asarray(emb[after]))
        S = np.stack([np.ldexp(a.astype(np.float64), b) for a, b in (ev.get_state(L) for L in range(11))])
        extra = dict(calls=calls, tokens=len(last), positions=len(before) + len(after), text_rows=int((S[9, 0, 1:81] != 0).any(1).sum()), cap=float(S[1, 0, 0, 2]),
                     arm=S[0, 10, 0, :3].tolist(), run=S[0, 8, 0, :3].tolist())
        kind = "no tool call" if not calls else "a tool call of at most 80 tokens" if len(last) <= 80 else "a tool call of more than 80 tokens"
    res, found = look(S, content, job)
    return dict(kind=kind, n=content[6], rows=res, found=found, **extra)


if __name__ == "__main__":
    if mode == "runs":
        jobs = list({hashlib.sha256(ln.encode()).digest(): ln for f in arg[1:] for ln in open(f) if '"rom"' in ln}.values())
    else:
        jobs = [("random", i) for i in range(int(arg[3]))]
        if mode == "host":
            jobs += [("program", f"{os.path.basename(f)}:{k}") for f in sorted(glob.glob(f"{arg[2]}/*.elf")) if not f.endswith(".qemu.elf") for k in range(2)]
    res = []
    with mp.get_context("spawn").Pool(int(procs), setup) as pool:
        for i, r in enumerate(pool.imap_unordered(one, jobs)):
            res.append(r)
            if i % 50 == 49:
                print(i + 1, "states, rows that are not as asked", sum(v[1] for x in res for v in x["rows"].values()), flush=True)
    s = dict(states=len(res), rows=sum(v[0] for x in res for v in x["rows"].values()), controls=CONTROLS * len(res), controls_found=sum(x["found"] for x in res), kinds={})
    for k in sorted({x["kind"] for x in res}):
        y = [x["rows"] for x in res if x["kind"] == k]
        f = {f: [sum(z[f][i] for z in y) for i in (0, 1)] for f in y[0]}
        s["kinds"][k] = dict(states=len(y), rows_not_as_asked=sum(v[1] for v in f.values()), fields_rows_and_bad_rows=f)
    if mode == "call":
        s.update(calls={str(k): sum(x["calls"] == k for x in res) for k in range(3)}, tokens_in_the_call=sorted({x["tokens"] for x in res}), positions=sum(x["positions"] for x in res),
                 text_rows=sorted({x["text_rows"] for x in res}), cap=sorted({x["cap"] for x in res}), arm=sorted({str(x["arm"]) for x in res}), run=sorted({str(x["run"]) for x in res}))
    json.dump(s, open(out, "w"), indent=1)
    print(json.dumps(s))
