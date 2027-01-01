"""One longer program on the published layers with everything kept, cut into pieces for the Lean test of `Net` (one text file for each part and piece).
usage: python3 streams2.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR OUT_DIR SEED PIECE"""
import os, pickle, random, sys
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from real11 import Real, TOK0
import emu, rvhost
from emu import asm as A
model, out, seed, piece = sys.argv[1], sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
os.makedirs(out, exist_ok=True)
R = random.Random(seed)
start, n0 = 32700, 0
ram, drom = np.zeros(8192, dtype=np.int64), np.zeros(32768, dtype=np.int64)
for i in range(3000):
    ram[R.randrange(8192)] = R.getrandbits(32)
    drom[R.randrange(32768)] = R.getrandbits(32)
text = {i: R.getrandbits(32) for i in range(4, 60)}
regs = [0] + [R.choice([R.getrandbits(32), R.getrandbits(R.randrange(1, 32)), 0x80000000, 0xFFFFFFFF, 0]) for _ in range(31)]
regs[1], regs[2], regs[3], regs[4] = 0x400, 0x20000, 0x8000, 0x7F00
rom, w = {}, start
hi = lambda: R.randrange(8, 32)


def put(x):
    global w
    rom[w] = x
    w += 1


for _ in range(150):
    c = R.random()
    if c < 0.28:
        k = R.choice([*emu.F3R, *emu.F3I, "slli", "srli", "srai", "lui", "auipc"])
        put(A(k, hi(), R.randrange(32), R.randrange(32)) if k in emu.F3R or k[:2] in ("sl", "sr") and k not in emu.F3I else A(k, hi(), R.randrange(32), R.randrange(-2048, 2048)) if k in emu.F3I
            else A(k, hi(), R.getrandbits(20)))
    elif c < 0.42:
        put(A(R.choice([*emu.F3M]), R.choice([0, hi(), hi(), hi()]), R.randrange(32), R.randrange(32)))
    elif c < 0.60:
        op = R.choice(["sb", "sh", "sw"])
        k = 1 << emu.F3S[op]
        b = R.choice([1, 4])
        put(A(op, R.randrange(32), k * (R.randrange(0, 64) // k) + (0 if b == 1 else 0xC0), b))
    elif c < 0.82:
        op = R.choice([*emu.F3L])
        k = 1 << (emu.F3L[op] & 3)
        b = R.choice([1, 1, 4, 2, 2 if os.environ.get("NOTEXT") else 3])     # NOTEXT: no loads from the text buffer, which the official model does not have
        put(A(op, R.choice([0, hi(), hi(), hi()]), k * (R.randrange(0, 200 if b == 3 else 64) // k) + (0xC0 if b == 4 else 0), b))
    elif c < 0.92:
        put(A(R.choice([*emu.F3B]), R.randrange(32), R.randrange(32), 8))
        put(A("addi", hi(), hi(), R.randrange(-100, 100)))
    elif c < 0.97:
        put(A("jal", R.choice([0, 5, 6]), 8))
        put(0)
    else:
        put(A("fence"))
put(R.choice([0, A("ebreak"), A("lw", 9, 1, 0)]))
e = emu.Emu(rom, ram.tolist(), drom.tolist(), text, regs, 0x40000 + 4 * start, n0)
want = [emu.BASE["GO"]] + e.run(700)
print("program", len(rom), "words, tokens", len(want), "ends with", e.end)
# the machine state after every record, from the emulator: position of the last token -> state
e2 = emu.Emu(rom, ram.tolist(), drom.tolist(), text, regs, 0x40000 + 4 * start, n0)
at, q = {2 + 1: (dict(e2.mem), list(e2.x), e2.pc, e2.n)}, 3
while e2.end is None:
    t = e2.record()
    q += len(t)
    if e2.end is None:
        at[q] = (dict(e2.mem), list(e2.x), e2.pc, e2.n)
ends = sorted(at)
HOLD = {ends[0], ends[len(ends) // 4], ends[len(ends) // 2], ends[-2], ends[-1]} if os.environ.get("HOLD") else set()
print("record ends", len(ends), "states to be compared after positions", sorted(HOLD))


def env_lines(f, name, anchor, n, x, mem):
    f.write(f"P {name} {anchor} {n} 0\nG {' '.join(map(str, x))}\n")
    r2 = ram.copy()
    for i, v in mem.items():
        r2[i] = v
    rq = {q: emu.packed(v, 0x40000 + 4 * q) for q, v in rom.items()}
    for q, v in rq.items():
        f.write(f"C {q} {v}\n")
    for c, arr in (("M", r2), ("D", drom)):
        for i in np.nonzero(arr)[0]:
            f.write(f"{c} {i} {int(arr[i])}\n")
    for i, v in text.items():
        f.write(f"Q {i} {v}\n")


def me(v):
    m, x = np.frexp(abs(v))
    m, x = int(m * 2 ** 53), int(x) - 53
    while m % 2 == 0:
        m, x = m // 2, x + 1
    return (m if v > 0 else -m), x


def hold_file(name, T, anchor, n, x, mem):
    with open(f"{out}/{name}.txt", "w") as f:
        env_lines(f, name, anchor, n, x, mem)
        for L, h, a, c in zip(*np.nonzero(T)):
            f.write("Z %d %d %d %d %d %d %d\n" % (2 * L + 1, h // 2, h % 2, a, c, *me(float(T[L, h, a, c]))))
        f.write("E\n")


r = Real(model, os.environ.get("DEV", "cuda"))
keep = {}
for L, layer in enumerate(r.layers):
    layer.post_attention_layernorm.register_forward_pre_hook(lambda m, i, L=L: keep.__setitem__(2 * L + 2, i[0][0, 0, 2560:].float().cpu().numpy()))
watch = lambda l, h: keep.__setitem__(2 * l + 3, h[0, 0, 2560:].float().cpu().numpy())
ca = r.cache()
X, ST = {}, {}
pos = 2


def one(t):
    global pos
    keep.clear()
    nxt = r.step(torch.tensor([t]), ca, watch)
    keep[1] = r.emb[t, 2560:].float().numpy()
    X[pos] = {k: v.astype(np.float64) for k, v in keep.items()}
    pos += 1
    return int(nxt[0])


nxt = one(248059)
rp = np.zeros(65536, dtype=np.int64)
for q, v in rom.items():
    rp[q] = emu.packed(v, 0x40000 + 4 * q)
S = rvhost.initial_states(regs, ram, rp, drom, start - n0)
for q in range(1, 81):
    ws = [text.get(4 * q + i, 0) for i in range(4)]
    if any(ws):
        for x in (0, 1):
            S[9][x, q, :2] = 1 << 24
            for i in range(32):
                S[9][x, q, 2 + i] = 128 * (ws[2 * x] >> i & 1)
                S[9][x, q, 34 + i] = 128 * (ws[2 * x + 1] >> i & 1)
r.write(ca, 0, np.stack([np.asarray(S[L], dtype=np.float32) for L in range(11)]))
ST[2] = r.states(ca)
if HOLD:
    hold_file("loaded_2", ST[2], start - n0, n0, regs, {})
toks = []
while True:
    toks.append(nxt - TOK0)
    nxt = one(nxt)
    if pos - 1 in HOLD:
        mem, x, pc, n = at[pos - 1]
        hold_file(f"hold_{pos - 1}", r.states(ca), (pc - 0x40000) // 4 - n, n, x, mem)
    if (pos - 1 - 2) % piece == 0:
        ST[pos - 1] = r.states(ca)
    if toks[-1] == emu.BASE["HALT"] or len(toks) > 900:
        break
last = pos - 1
if HOLD:
    mem, x, pc, n = at[ends[-1]]                                 # behind the end mark: the same registers and memory, one instruction more
    hold_file(f"hold_end_{pos - 1}", r.states(ca), (pc - 0x40000) // 4 - n, n + 1, x, mem)
    print("tokens as my emulator says:", toks == want, "; last token", emu.tname(toks[-1]), "at position", pos - 1)
    sys.exit()
ST[last] = r.states(ca)
print("tokens as my emulator says:", toks == want, "; positions 3 to", last, "; families", {f: sum(1 for t in toks if emu.tname(t).split("(")[0] == f) for f, _ in emu.FAM})


def me(v):
    m, x = np.frexp(abs(v))
    m, x = int(m * 2 ** 53), int(x) - 53
    while m % 2 == 0:
        m, x = m // 2, x + 1
    return (m if v > 0 else -m), x


cuts = sorted(ST)
for a, b in zip(cuts, cuts[1:]):                                # positions a + 1 .. b, states after a and after b
    for l in range(1, 23):
        with open(f"{out}/p{l}_{a}.txt", "w") as f:
            f.write(f"F {a + 1} {b}\n")
            for n in range(max(2, a - 2), b + 1):
                for tag, q in (("X", l), ("Y", l + 1)):
                    for s in np.nonzero(X[n][q])[0]:
                        f.write("%s %d %d %d %d\n" % (tag, n, s, *me(X[n][q][s])))
            if l % 2:
                for tag, T in (("Z", ST[a]), ("W", ST[b])):
                    for h, y, c in zip(*np.nonzero(T[l // 2])):
                        f.write("%s %d %d %d %d %d %d\n" % (tag, h // 2, h % 2, y, c, *me(float(T[l // 2][h, y, c]))))
            f.write("E\n")
print("pieces", len(cuts) - 1, "cuts", cuts)
# the next token as the code columns spell it, and as the last norm and the head choose it
FAMS = [n for n, _ in emu.FAM]
ok = 0
for n in range(3, last):
    y = X[n][23]
    assert (np.abs(y[194:215]) == 2.0 ** -20).all() and y[216] == 1 and not y[np.r_[0:194, 215, 217:1408]].any(), n
    b = (y[194:215] > 0).astype(int)
    ok += emu.tok(FAMS[int((b[:5] << np.arange(5)).sum())], int((b[5:] << np.arange(16)).sum())) == toks[n + 1 - 3]
print("positions at which the stream behind the last part is `Spells` of the next token, all 1,408 columns:", ok, "of", last - 3)
pickle.dump(dict(toks=toks, start=start, regs=regs), open(f"{out}/run.pkl", "wb"))
