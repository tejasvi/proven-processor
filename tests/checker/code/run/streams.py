"""One short program on the published layers with everything kept: the stream before and behind every part at every position, and the states before and after the run;
one text file per part for the Lean test of `Net`.   usage: python3 streams.py MODEL_DIR HARNESS_DIR OUT_DIR"""
import os, random, sys
sys.path.insert(0, sys.path[0]), sys.path.insert(0, sys.argv[2])
import numpy as np
import torch
from real11 import Real, TOK0
import emu, rvhost
from emu import asm as A
model, _, out = sys.argv[1:4]
os.makedirs(out, exist_ok=True)
R = random.Random(9)
start = 32760                                                 # the program crosses from the first half of the code memory to the second
code = [A("addi", 1, 0, -3), A("lui", 2, 0x12345), A("sw", 2, 0x7C, 0), A("sb", 1, 0x7D, 0), A("lw", 3, 0x7C, 0), A("mul", 4, 2, 3), A("div", 5, 2, 7), A("remu", 6, 3, 7),
        A("lui", 8, 0x20), A("lh", 9, 0x46, 8), A("beq", 0, 0, 12), A("ebreak"), A("ebreak"), A("jal", 10, 8), A("ebreak"), A("srai", 11, 2, 7), A("sltu", 12, 1, 2),
        A("sh2add", 13, 1, 2), A("sh", 13, 0x4002, 0) if False else A("sh", 13, 0x402, 0), A("lbu", 14, 0x403, 0), A("lui", 15, 0x8), A("lw", 16, 0x14, 15), A("lw", 17, 0, 15), A("bne", 1, 2, 8), A("ebreak"),
        A("lb", 18, 1, 14), A("sw", 1, -4, 15), A("lw", 0, -4, 15), A("jalr", 0, 0, 0)]
rom = {start + i: w for i, w in enumerate(code)}
regs = [0] * 32
regs[7] = 0x123
n0 = 61
ram, drom = np.zeros(8192, dtype=np.int64), np.zeros(32768, dtype=np.int64)
for i in range(60):
    ram[R.choice([R.randrange(8192), R.randrange(40), 8191 - R.randrange(20)])] = R.getrandbits(32)
    drom[R.choice([R.randrange(32768), R.randrange(40)])] = R.getrandbits(32)
text = {i: R.getrandbits(32) for i in range(4, 40)}
e = emu.Emu(rom, ram.tolist(), drom.tolist(), text, regs, 0x40000 + 4 * start, n0)
want = [emu.BASE["GO"]] + e.run(400)
r = Real(model, os.environ.get("DEV", "cuda"))
keep = {}
for L, layer in enumerate(r.layers):
    layer.post_attention_layernorm.register_forward_pre_hook(lambda m, i, L=L: keep.__setitem__(2 * L + 2, i[0][0, 0, 2560:].float().cpu().numpy()))
watch = lambda l, h: keep.__setitem__(2 * l + 3, h[0, 0, 2560:].float().cpu().numpy())
ca = r.cache()
X = []


def one(t):
    keep.clear()
    nxt = r.step(torch.tensor([t]), ca, watch)
    keep[1] = r.emb[t, 2560:].float().numpy()
    X.append({k: v.astype(np.float64) for k, v in keep.items()})
    return int(nxt[0])


nxt = one(248059)
rp = np.zeros(65536, dtype=np.int64)
for w, v in rom.items():
    rp[w] = emu.packed(v, 0x40000 + 4 * w)
S = rvhost.initial_states(regs, ram, rp, drom, start - n0)
S0 = S[0].astype(np.float32)
S0[2, 0, 2] = 128.0 * 2.0 ** -n0
S[0] = S0
for q in range(1, 81):                                         # the text buffer: a few rows with random bytes, the others never written
    ws = [text.get(4 * q + i, 0) for i in range(4)]
    if any(ws):
        for x in (0, 1):
            S[9][x, q, :2] = 1 << 24
            for i in range(32):
                S[9][x, q, 2 + i] = 128 * (ws[2 * x] >> i & 1)
                S[9][x, q, 34 + i] = 128 * (ws[2 * x + 1] >> i & 1)
S = np.stack([np.asarray(S[L], dtype=np.float32) for L in range(11)])
r.write(ca, 0, S)
S = r.states(ca)
toks = []
while True:
    toks.append(nxt - TOK0)
    nxt = one(nxt)
    if toks[-1] == emu.BASE["HALT"] or len(toks) > 200:
        break
print("tokens as my emulator says:", toks == want, len(toks), " ".join(emu.tname(t) for t in toks))
Z = r.states(ca)


def me(v):
    m, x = np.frexp(abs(v))
    m, x = int(m * 2 ** 53), int(x) - 53
    while m % 2 == 0:
        m, x = m // 2, x + 1
    return (m if v > 0 else -m), x


for l in range(1, 23):
    with open(f"{out}/part{l}.txt", "w") as f:
        for i, k in enumerate(X):
            for tag, q in (("X", l), ("Y", l + 1)):
                for s in np.nonzero(k[q])[0]:
                    f.write("%s %d %d %d %d\n" % (tag, i + 2, s, *me(k[q][s])))
        if l % 2:
            for tag, T in (("Z", S), ("W", Z)):
                for h, a, c in zip(*np.nonzero(T[l // 2])):
                    f.write("%s %d %d %d %d %d %d\n" % (tag, h // 2, h % 2, a, c, *me(float(T[l // 2][h, a, c]))))
        f.write(f"E {len(X) + 1}\n")
# the starting states of this run for the check of `Loaded`
with open(f"{out}/loaded.txt", "w") as f:
    f.write(f"P witness {start - n0} {n0} 0\nG {' '.join(map(str, regs))}\n")
    for c, arr in (("C", rp), ("M", ram), ("D", drom)):
        for i in np.nonzero(arr)[0]:
            f.write(f"{c} {i} {int(arr[i])}\n")
    for i, v in text.items():
        f.write(f"Q {i} {v}\n")
    for L, h, a, c in zip(*np.nonzero(S)):
        f.write("Z %d %d %d %d %d %d %d\n" % (2 * L + 1, h // 2, h % 2, a, c, *me(float(S[L, h, a, c]))))
    f.write("E\n")
# the states after the run, with the machine state that my emulator ends in: can a second run start from here?
e.pc, e.n = e.pc, e.n
with open(f"{out}/after.txt", "w") as f:
    f.write(f"P after_the_run {(e.pc - 0x40000) // 4 - e.n} {e.n} 0\nG {' '.join(map(str, e.x))}\n")
    r2 = ram.copy()
    for i, v in e.mem.items():
        r2[i] = v
    for c, arr in (("C", rp), ("M", r2), ("D", drom)):
        for i in np.nonzero(arr)[0]:
            f.write(f"{c} {i} {int(arr[i])}\n")
    for i, v in text.items():
        f.write(f"Q {i} {v}\n")
    for L, h, a, c in zip(*np.nonzero(Z)):
        f.write("Z %d %d %d %d %d %d %d\n" % (2 * L + 1, h // 2, h % 2, a, c, *me(float(Z[L, h, a, c]))))
    f.write("E\n")
# what the 21 code columns behind the last part spell, against the next token
FAMS = [n for n, _ in emu.FAM]
ok = 0
for i in range(1, len(X) - 1):
    y = X[i][23][194:215]
    assert (np.abs(y) == 2.0 ** -20).all(), i
    b = (y > 0).astype(int)
    f, q = int((b[:5] << np.arange(5)).sum()), int((b[5:] << np.arange(16)).sum())
    ok += emu.tok(FAMS[f], q) == toks[i]
print("positions at which the code columns hold +-2^-20 and spell the next token:", ok, "of", len(X) - 2)
print("positions", len(X), "largest text column at machine tokens is not kept here; files written")
