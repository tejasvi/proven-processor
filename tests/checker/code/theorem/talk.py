"""Conversations on the published layers: the host writes the states once; then several calls follow one another without any help of the host: a run up to its end mark, text with a tool call of at most
80 tokens, the model's own start token, the next run from the instruction behind the one that ended the run before.  Tokens against my emulator, streams and states kept.
usage: python3 talk.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR OUT_DIR SEED COUNT"""
import json, os, random, sys
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from real11 import Real, TOK0
import emu, rvhost
from emu import asm as A
out, seed, count = sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
os.makedirs(out, exist_ok=True)
OPEN, CLOSE = 248058, 248059
r = Real(sys.argv[1])
jl = open(out + ".jsonl", "w")


def me(v):
    m, x = np.frexp(abs(v))
    m, x = int(m * 2 ** 53), int(x) - 53
    while m % 2 == 0:
        m, x = m // 2, x + 1
    return (m if v > 0 else -m), x


def text_words(S9):
    """the words of the text buffer as the states hold them: rows 1 to 80, two halves of 64 bits"""
    t = {}
    for q in range(1, 81):
        for x in (0, 1):
            row = S9[x, q]
            for k in (0, 1):
                w = sum(1 << i for i in range(32) if row[2 + 32 * k + i] == 128)
                if w:
                    t[4 * q + 2 * x + k] = w
    return t


def state_file(name, T, anchor, n, regs, mem, rp, ram, drom, text):
    with open(f"{out}/{name}.txt", "w") as f:
        f.write(f"P {name} {anchor} {n} 0\nG {' '.join(map(str, regs))}\n")
        for q, v in rp.items():
            f.write(f"C {q} {v}\n")
        r2 = dict(ram)
        r2.update(mem)
        for c, d in (("M", r2), ("D", drom), ("Q", text)):
            for i, v in d.items():
                if v:
                    f.write(f"{c} {i} {v}\n")
        for L, h, a, c in zip(*np.nonzero(T)):
            f.write("Z %d %d %d %d %d %d %d\n" % (2 * L + 1, h // 2, h % 2, a, c, *me(float(T[L, h, a, c]))))
        f.write("E\n")


bad = runs = ntok = 0
ends = {}
for c in range(count):
    R = random.Random(seed * 1000 + c)
    start = R.randrange(100, 60000)
    hi = lambda: R.randrange(8, 32)
    regs = [0] + [R.choice([R.getrandbits(32), R.getrandbits(R.randrange(1, 32)), 0x80000000, 0xFFFFFFFF, 0]) for _ in range(31)]
    regs[1], regs[2], regs[3] = 0x400, 0x20000, 0x8000
    ram, drom = {R.randrange(8192): R.getrandbits(32) for _ in range(600)}, {R.randrange(32768): R.getrandbits(32) for _ in range(600)}
    for i in range(0x100, 0x140):
        ram[i] = R.getrandbits(32)
    calls = R.randrange(2, 5)
    raw, w = {}, start
    for k in range(calls):
        for _ in range(R.randrange(3, 25)):
            d = R.random()
            if d < 0.4:
                x = A(R.choice([*emu.F3R, *emu.F3M]), hi(), R.randrange(32), R.randrange(32))
            elif d < 0.55:
                x = A(R.choice([*emu.F3I]), hi(), R.randrange(32), R.randrange(-2048, 2048))
            elif d < 0.7:
                op = R.choice(["sb", "sh", "sw"]); s = 1 << emu.F3S[op]
                x = A(op, R.randrange(32), s * (R.randrange(0, 64) // s), 1)
            elif d < 0.85:
                op = R.choice([*emu.F3L]); s = 1 << (emu.F3L[op] & 3)
                x = A(op, hi(), s * (R.randrange(0, 64) // s), R.choice([1, 2]))
            elif d < 0.93 and k:
                op = R.choice([*emu.F3L]); s = 1 << (emu.F3L[op] & 3)
                x = A(op, hi(), 16 + s * (R.randrange(0, 200) // s), 3)     # the text of the tool call before
            else:
                x = A(R.choice([*emu.F3B]), R.randrange(32), R.randrange(32), 4)
            raw[w] = x
            w += 1
        raw[w] = R.choice([A("ebreak"), A("lw", 9, 1, 0), A("sb", 3, 0, 2), 0])
        w += 1
    rp = {q: emu.packed(v, 0x40000 + 4 * q) for q, v in raw.items()}
    rom, ra, dr = np.zeros(65536, dtype=np.int64), np.zeros(8192, dtype=np.int64), np.zeros(32768, dtype=np.int64)
    for a, d in ((rom, rp), (ra, ram), (dr, drom)):
        for i, v in d.items():
            a[i] = v
    ca = r.cache()
    ids, res, forced, resp = [], [], [], {}

    def one(t, f=False):
        row = np.zeros((11, 1408), dtype=np.uint16)
        nxt = int(r.step(torch.tensor([t]), ca, lambda l, h: row.__setitem__(l, h[0, 0, 2560:].view(torch.int16).cpu().numpy().view(np.uint16)))[0])
        ids.append(t); res.append(row); forced.append(int(f))
        return nxt

    nxt = one(CLOSE, True)
    S0 = rvhost.initial_states(regs, ra, rom, dr, start)
    r.write(ca, 0, [S0[L] for L in range(11)])
    e = emu.Emu(raw, [int(x) for x in ra], [int(x) for x in dr], {}, regs, 0x40000 + 4 * start, 0)
    ok = True
    for k in range(calls):
        want = [emu.BASE["GO"]] + e.run(4000)
        got = []
        while len(got) < len(want) + 2:
            got.append(nxt - TOK0)
            nxt = one(nxt)
            if got[-1] == emu.BASE["HALT"]:
                break
        runs += 1
        ntok += len(got)
        ends[e.end] = ends.get(e.end, 0) + 1
        if got != want:
            ok = False
            print("conversation", c, "call", k, "DIFFERENT", [emu.tname(x) for x in got[:12]], [emu.tname(x) for x in want[:12]], e.end)
            break
        if k == calls - 1:
            break
        # text, a tool call, and the next start: the machine stands behind the instruction that ended the run
        for _ in range(R.choice([0, 1, 5, 20])):
            one(R.randrange(0, 248000), True)
        if R.random() < 0.3:                                     # a call before the one that matters
            one(OPEN, True)
            for _ in range(R.randrange(0, 20)):
                one(R.randrange(0, 248000), True)
            one(CLOSE, True)
            for _ in range(R.randrange(1, 4)):
                one(R.randrange(0, 248000), True)
        one(OPEN, True)
        for _ in range(R.choice([int(x) for x in os.environ.get("CALLS", "0,1,7,40,79,80").split(",")])):
            one(R.randrange(0, 248000), True)
        nxt = one(CLOSE, True)
        T = r.states(ca)
        e.pc, e.n, e.end, e.text = e.pc + 4, e.n + 1, None, text_words(T[9])
        if c < 6:
            state_file(f"wait_{c}_{k}", T, (e.pc - 0x40000) // 4 - e.n, e.n, e.x, e.mem, rp, {i: int(v) for i, v in enumerate(ra) if v}, {i: int(v) for i, v in enumerate(dr) if v}, e.text)
    bad += not ok
    np.savez(f"{out}/talk{c}.npz", ids=np.array(ids, dtype=np.int64))
    np.save(f"{out}/talk{c}.resid.npy", np.stack(res))
    jl.write(json.dumps(dict(name=f"talk{c}", pc=0x40000 + 4 * start, regs=regs, rom={str(i): [v] for i, v in raw.items()}, ram={str(i): [int(v)] for i, v in enumerate(ra) if v},
                             drom={str(i): [int(v)] for i, v in enumerate(dr) if v}, forced=forced, max_tokens=0)) + "\n")
    print("conversation", c, "calls", calls, "positions", len(ids), "as my emulator" if ok else "DIFFERENT", flush=True)
print("conversations", count, "different", bad, "; runs", runs, "tokens of the machine", ntok, "ends", ends)
