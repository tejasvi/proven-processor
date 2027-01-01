"""Are the hypotheses of the Lean theorem true of the real streams, is the real layer equal to the exact arithmetic of the statement, and do the
result columns hold the right result?

usage: python3 check_streams.py RUN_DIR LEAN_DIR FILE_DIR
RUN_DIR/x.npy, meta.json: my run; LEAN_DIR/tables.txt: T0 as Lean evaluates it; FILE_DIR/file_L.txt: weights as my reader found them.
"""
import json, sys
from collections import Counter
import numpy as np

run, lean, file = sys.argv[1:4]
own, slot, level = {}, {}, {}
for line in open(f"{lean}/tables.txt"):
    f = line.split("\t")
    if f[0] == "v":
        slot[int(f[1])], level[int(f[1])] = int(f[2]), int(f[4])
    else:
        own[int(f[1]), int(f[2])] = int(f[3])


def num(p):
    """exact value of 16-bit patterns, in double precision"""
    p = np.asarray(p, dtype=np.uint32)
    return (p << 16).astype(np.uint32).view(np.float32).astype(np.float64)


def unit_exp(a):
    """the largest e with all numbers of a multiples of 2^e (None if all are 0)"""
    a = a[a != 0]
    if not a.size:
        return None
    m, e = np.frexp(np.abs(a))
    m = (m * 256).astype(np.int64)          # 8 significant bits
    assert (m == np.frexp(np.abs(a))[0] * 256).all()
    low = np.log2((m & -m).astype(np.float64)).astype(int)
    return int((e - 8 + low).min())


X = np.load(f"{run}/x.npy")
meta = json.load(open(f"{run}/meta.json"))
x = num(X)                                # part, step, program, column
pos = [(t, b) for b, c in enumerate(meta["cur"]) for t in range(len(c))]
sel_t, sel_b = np.array([p[0] for p in pos]), np.array([p[1] for p in pos])
S = {l: x[l - 10][sel_t, sel_b] for l in range(10, 22)}   # position, column
cur = [meta["cur"][b][t] for t, b in pos]
n = len(pos)
print("positions", n, "by operation", dict(Counter(c["op"] for c in cur)), "of them at a refresh of the counter", sum("refresh" in c for c in cur))
res = {}


def tell(name, bad, total):
    res[name] = int(bad)
    print(f"{name}: {total} checked, {int(bad)} violated")


C = np.arange(1408)
# Run.cst, Run.empty
tell("cst (62 constant columns hold 2^40 before part 10)", (S[10][:, :62] != 2.0 ** 40).sum(), S[10][:, :62].size)
e = np.array([s for s in range(62, 1408) if own[10, s] == 4095])
tell(f"empty ({len(e)} columns that the table calls empty hold 0 before part 10)", (S[10][:, e] != 0).sum(), S[10][:, e].size)
# Run.attn
for l in range(11, 21, 2):
    same = np.array([s for s in range(1408) if s < 62 or own[l + 1, s] == own[l, s]])
    new = np.array([s for s in range(1408) if not (s < 62 or own[l + 1, s] == own[l, s])], dtype=int)
    tell(f"attn, part {l} ({len(same)} columns unchanged; {len(new)} may change)", (S[l + 1][:, same] != S[l][:, same]).sum(), S[l][:, same].size)
    if len(new):
        print("   columns that change in some position:", int((S[l + 1][:, new] != S[l][:, new]).any(0).sum()), "of", len(new))
# Run.ff: the real layer against exact arithmetic with my own reading of the weights
for l in range(10, 21, 2):
    L = l // 2 - 1
    G, U, D, O = np.zeros((9216, 1408)), np.zeros((9216, 1408)), np.zeros(9216), np.full(9216, -1)
    for line in open(f"{file}/file_{L}.txt"):
        i, d, u, g = line.rstrip("\n").split("\t")
        i = int(i)
        (c, p), = [tuple(map(int, z.split(":"))) for z in d.split()]
        D[i], O[i] = num(p), c - 2560
        for M, row in ((U, u), (G, g)):
            for z in row.split():
                c, p = map(int, z.split(":"))
                M[i, c - 2560] = num(p)
    y = S[l] / 2.0 ** 37
    used = ((G != 0) | (U != 0)).any(0)
    ey = unit_exp(y[:, used])
    worst = 0.0
    for M in (G, U):
        em = unit_exp(M)
        worst = max(worst, float((np.abs(y) @ np.abs(M).T).max() / 2.0 ** (ey + em)))
    gate, up = y @ G.T, y @ U.T
    act = np.maximum(gate, 0) * up                                   # both factors are small multiples of their units
    prod = act * D
    ep = unit_exp(D)
    add = np.zeros((n, 1408))
    big = np.zeros((n, 1408))
    for i in np.nonzero(O >= 0)[0]:
        add[:, O[i]] += prod[:, i]
        big[:, O[i]] += np.abs(prod[:, i])
    # the unit of every product: multiples of 2^q for one q, tested on the numbers themselves
    q = 0
    while (prod * 2.0 ** -q != np.floor(prod * 2.0 ** -q)).any():
        q -= 1
    want = S[l] + add
    tell(f"ff, part {l} (layer {L}): real stream behind it = stream in front + exact sum of {int((O >= 0).sum())} units, all 1,408 columns",
         (want != S[l + 1]).sum(), want.size)
    print(f"   double precision is exact here: rows need at most {np.log2(worst):.1f} bits, output sums {np.log2(max(big.max(), 1) / 2.0 ** q):.1f} bits; "
          f"units open somewhere {int((gate > 0).any(0).sum())} of {int((O >= 0).sum())}; smallest open gate {gate[gate > 0].min()}, largest closed {gate[(gate <= 0) & (O >= 0)[None]].max()}, zero gates {int(((gate == 0) & (O >= 0)[None]).sum())}")
# Start
bit = lambda w: np.array([[(v >> i) & 1 for i in range(32)] for v in w], dtype=np.float64)
A = S[10][:, [slot[761 + i] for i in range(32)]]
Bv = S[10][:, [slot[793 + i] for i in range(32)]]
tell("regA (columns of values 761.. hold the first operand of the emulator)", (A != bit([c["a"] for c in cur])).sum(), A.size)
tell("regB (columns of values 793.. hold the second operand of the emulator)", (Bv != bit([c["b"] for c in cur])).sum(), Bv.size)
num_of = {"add": 13, "sub": 14, "sll": 15, "slt": 16, "sltu": 17, "xor": 18, "srl": 19, "sra": 20, "or": 21, "and": 22}
mk = S[10][:, [slot[566 + v] for v in range(59)]]
want = np.array([[float(v == num_of[c["op"]]) for v in range(59)] for c in cur])
tell("mark (59 mark columns: only the one of the operation is 1)", (mk != want).sum(), mk.size)
early = [1] + [*range(120, 132)] + [*range(368, 434)] + [*range(521, 537)] + [*range(566, 650)] + [*range(761, 896)]
ev = S[10][:, [slot[v] for v in early]]
tell(f"rest ({len(early)} values that later parts read are 0 or 1)", ((ev != 0) & (ev != 1)).sum(), ev.size)
print("   of these columns, always 0:", int((ev == 0).all(0).sum()), "always 1:", int((ev == 1).all(0).sum()), "both occur:", int(((ev == 0).any(0) & (ev == 1).any(0)).sum()))
# Reads
mem = S[16][:, [slot[2689 + i] for i in range(32)]]
tell("ram (32 columns 0 or 1 before part 16)", ((mem != 0) & (mem != 1)).sum(), mem.size)
print("   positions where a word other than 0 was read:", int(mem.any(1).sum()))
dat = S[18][:, [slot[2721 + k] for k in range(4)]] * 256
tell("data (4 columns n/256, n in 0..255, before part 18)", ((dat != np.floor(dat)) | (dat < 0) | (dat > 255)).sum(), dat.size)
print("   positions where a word other than 0 was read:", int(dat.any(1).sum()))
tx = S[20][:, [slot[2757 + i] for i in range(32)]]
tell("text (32 columns 0 or 1 before part 20)", ((tx != 0) & (tx != 1)).sum(), tx.size)
print("   positions where a word other than 0 was read:", int(tx.any(1).sum()))
# the conclusion
val = S[21][:, [slot[2881 + i] for i in range(32)]]
okrow = (val == bit([c["res"] for c in cur])).all(1)
tell("Shows (32 result columns behind the feed-forward part of layer 9 hold the emulator's result)", (~okrow).sum(), n)
per = Counter(c["op"] for c, o in zip(cur, okrow) if o)
print("right results by operation:", dict(per))
print("columns:", "A", [slot[761 + i] + 2560 for i in range(32)], "B", [slot[793 + i] + 2560 for i in range(32)], "marks", [slot[566 + v] + 2560 for v in range(59)],
      "result", [slot[2881 + i] + 2560 for i in range(32)])
print("ALL HOLD" if not any(res.values()) else "VIOLATIONS: " + str({k: v for k, v in res.items() if v}))
