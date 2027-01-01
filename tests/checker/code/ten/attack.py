"""An attempt to break the theorem on made-up streams, in exact integer arithmetic with the weights that my reader took from the file.

usage: python3 attack.py LEAN_DIR FILE_DIR SEED SAMPLES [RUN_DIR]
Every stream meets the hypotheses of the theorem and is as nasty as they allow: the operands from edge values and random words, every other
value that must be 0 or 1 at random, every column that the theorem leaves free filled with arbitrary multiples of 1/256 (some huge), every memory
read at random, free columns of the attention parts arbitrary.  Then the six feed-forward parts are applied exactly and the 32 result columns compared.
With RUN_DIR the real streams of run_ten.py go through the same exact evaluation as well.
"""
import json, sys
import numpy as np

lean, file, seed, N = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
own, slot = {}, {}
for line in open(f"{lean}/tables.txt"):
    f = line.split("\t")
    if f[0] == "v":
        slot[int(f[1])] = int(f[2])
    else:
        own[int(f[1]), int(f[2])] = int(f[3])


def split16(p):
    """pattern -> (integer mantissa with sign, exponent of two); exact"""
    p = np.asarray(p, dtype=np.int64)
    e, m = p >> 7 & 255, p & 127
    assert (e < 255).all() and (e > 0).all()
    return np.where(p >> 15 == 1, -(128 + m), 128 + m), e - 134          # value = m * 2^(e-134)


class Rows:
    """sparse rows with integer weights: value of row i = 2^exp[i] * sum_j w_ij * y_j, where y_j = x_j / 2^40 for the constant columns and 256 x_j otherwise
    (x_j is divided by 2^37 by the norm)"""

    def __init__(self, rows):
        self.i, self.j, w, ex = [], [], [], []
        for i, row in rows:
            for z in row.split():
                c, p = map(int, z.split(":"))
                m, e = split16([p])
                c -= 2560
                e = int(e[0]) - 37 + (40 if c < 62 else -8)
                m = int(m[0])
                while m % 2 == 0:
                    m //= 2
                    e += 1
                self.i.append(i), self.j.append(c), w.append(m), ex.append(e)
        self.i, self.j, ex = map(np.array, (self.i, self.j, ex))
        self.n = int(self.i.max()) + 1
        self.exp = np.full(self.n, 10 ** 6)
        np.minimum.at(self.exp, self.i, ex)
        sh = ex - self.exp[self.i]
        assert sh.max() < 40
        self.w = np.array(w, dtype=np.int64) << sh
        self.start = np.nonzero(np.r_[True, self.i[1:] != self.i[:-1]])[0]
        assert (self.i[self.start] == np.arange(self.n)).all()

    def __call__(self, y):
        t = y[:, self.j] * self.w                                        # position, entry
        big = np.add.reduceat(np.abs(y[:, self.j]).astype(np.float64) * np.abs(self.w), self.start, axis=1).max()
        assert big < 2 ** 62, big
        return np.add.reduceat(t, self.start, axis=1)


class Part:
    def __init__(self, L):
        lines = [l.rstrip("\n").split("\t") for l in open(f"{file}/file_{L}.txt")]
        assert [int(l[0]) for l in lines] == list(range(len(lines)))
        self.up, self.gate = Rows([(int(l[0]), l[2]) for l in lines]), Rows([(int(l[0]), l[3]) for l in lines])
        d = [l[1].split(":") for l in lines]
        self.out = np.array([int(x[0]) - 2560 for x in d])
        c, ce = split16([int(x[1]) for x in d])
        self.c, self.e = c, ce + self.up.exp + self.gate.exp            # contribution = c * up * gate+ * 2^e

    def __call__(self, y):
        """y in the scaled integers; returns the scaled integers behind the part (columns 62 .. 1407 only are written)"""
        g, u = np.maximum(self.gate(y), 0), self.up(y)
        self.open = g > 0
        t = g.astype(object) * u.astype(object) if (np.abs(g).max() * np.abs(u).max().astype(np.float64)) > 2 ** 50 else g * u
        # scaled contribution: 256 * c * u * g * 2^e must be summed exactly
        E = int(self.e.min()) + 8
        assert E <= 0 or True
        f = np.array([int(c) << int(e + 8 - E) for c, e in zip(self.c, self.e)], dtype=object)
        add = np.zeros((len(y), 1408), dtype=object)
        nz = np.nonzero(self.open.any(0))[0]
        for k in nz:
            add[:, self.out[k]] += t[:, k].astype(object) * f[k]
        if E < 0:
            q = 1 << -E
            assert not (add % q != 0).any(), "a sum is no multiple of 1/256"
            add = add // q
        else:
            add = add * (1 << E)
        r = y.astype(object) + add
        assert (np.abs(r) < 2 ** 62).all()
        return r.astype(np.int64)


parts = {l: Part(l // 2 - 1) for l in range(10, 21, 2)}
M32 = 0xFFFFFFFF
sg = lambda v: v - 2 ** 32 if v >> 31 else v
UOP = dict(add=13, sub=14, sll=15, slt=16, sltu=17, xor=18, srl=19, sra=20, **{"or": 21, "and": 22})
F = {"add": lambda a, b: a + b & M32, "sub": lambda a, b: a - b & M32, "sll": lambda a, b: a << b % 32 & M32, "srl": lambda a, b: a >> b % 32,
     "sra": lambda a, b: sg(a) >> b % 32 & M32, "slt": lambda a, b: int(sg(a) < sg(b)), "sltu": lambda a, b: int(a < b), "xor": lambda a, b: a ^ b,
     "or": lambda a, b: a | b, "and": lambda a, b: a & b}
early = [1] + [*range(120, 132)] + [*range(368, 434)] + [*range(521, 537)] + [*range(566, 650)] + [*range(761, 896)]
res_cols = np.array([slot[2881 + i] for i in range(32)])
rng = np.random.default_rng(seed)
EDGE = [0, 1, 2, 15, 16, 31, 32, 33, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFF0000, 0xFFFF, 0x55555555, 0xAAAAAAAA, 0xFFFFFFF0, 0x0FFFFFFF, 0xF0000000]
free10 = [s for s in range(62, 1408) if own[10, s] != 4095 and own[10, s] not in set(early)]
empty = [s for s in range(62, 1408) if own[10, s] == 4095]
print("free columns before part 10:", len(free10), "empty:", len(empty), "fixed to 0/1:", len(early))
readcols = {16: [slot[2689 + i] for i in range(32)], 18: [slot[2721 + i] for i in range(4)], 20: [slot[2757 + i] for i in range(32)]}


def garbage(shape, wild):
    g = rng.integers(-2560, 2561, shape)
    return np.where(rng.random(shape) < 0.1, g * 1000, g) if wild else g


wrong = 0
done = {}
B = 100
import os
CONTROL = os.environ.get("CONTROL", "")          # break one hypothesis on purpose, to see that the comparison can fail
if CONTROL == "weight":                          # one output weight of layer 9 with the other sign
    k = int(np.nonzero(np.isin(parts[20].out, res_cols))[0][0])
    parts[20].c = parts[20].c.copy()
    parts[20].c[k] *= -1
for block in range(0, N, B):
    ops = [list(UOP)[k] for k in rng.integers(0, 10, B)]
    ab = [[EDGE[rng.integers(len(EDGE))] if rng.random() < 0.4 else int(rng.integers(0, 2 ** 32)) if rng.random() < 0.8 else int(rng.integers(0, 2 ** int(rng.integers(1, 32)))) for _ in range(2)] for _ in range(B)]
    for k in range(0, B, 7):
        ab[k][1] = ab[k][0] if rng.random() < 0.5 else (ab[k][0] + int(rng.integers(-1, 2))) & M32      # equal or neighbouring operands
    y = np.zeros((B, 1408), dtype=np.int64)
    y[:, :62] = 1
    y[:, free10] = garbage((B, len(free10)), True)
    y[:, [slot[v] for v in early]] = 256 * rng.integers(0, 2, (B, len(early)))
    for i in range(32):
        y[:, slot[761 + i]] = [256 * (a >> i & 1) for a, _ in ab]
        y[:, slot[793 + i]] = [256 * (b >> i & 1) for _, b in ab]
    for v in range(59):
        y[:, slot[566 + v]] = [256 * (v == UOP[o]) for o in ops]
    if CONTROL == "empty":
        y[:, empty] = garbage((B, len(empty)), False)
    if CONTROL == "mark":                        # a second mark
        for k in range(B):
            y[k, slot[566 + int(rng.integers(0, 59))]] = 256
    if CONTROL == "rest":                        # the 0/1 values that are neither operands nor marks take other values
        c = [slot[v] for v in early if not (566 <= v < 625 or 761 <= v < 825)]
        y[:, c] = garbage((B, len(c)), False)
    for l in range(10, 21):
        if l % 2 == 0:
            y = parts[l](y)
        else:
            new = [s for s in range(62, 1408) if own[l + 1, s] != own[l, s]]
            y[:, new] = garbage((B, len(new)), True)
            if l + 1 in readcols:
                c = readcols[l + 1]
                y[:, c] = rng.integers(0, 256, (B, 4)) if l == 17 else 256 * rng.integers(0, 2, (B, 32))
                if CONTROL == "reads":           # memory reads that are neither bits nor bytes
                    y[:, c] = garbage((B, len(c)), False)
    for k in range(B):
        r = F[ops[k]](*ab[k])
        ok = all(int(y[k, res_cols[i]]) == 256 * (r >> i & 1) for i in range(32))
        done[ops[k]] = done.get(ops[k], 0) + 1
        if not ok:
            wrong += 1
            if not CONTROL: print("WRONG", ops[k], [hex(v) for v in ab[k]], hex(r), y[k, res_cols].tolist())
print("control:", CONTROL or "none", "; made-up streams", sum(done.values()), done, "wrong results:", wrong)

if len(sys.argv) > 5:
    X = np.load(f"{sys.argv[5]}/x.npy")
    meta = json.load(open(f"{sys.argv[5]}/meta.json"))
    pos = [(t, b) for b, c in enumerate(meta["cur"]) for t in range(len(c))]
    t, b = np.array(pos).T


    def scaled(p):
        v = (p.astype(np.uint32) << 16).view(np.float32).astype(np.float64)
        v = np.where(np.arange(1408) < 62, v / 2.0 ** 40, v * 256)
        return v
    bad = tot = notint = 0
    for l in range(10, 21, 2):
        a, z = scaled(X[l - 10][t, b]), scaled(X[l - 9][t, b])
        used = np.zeros(1408, dtype=bool)
        used[parts[l].gate.j] = used[parts[l].up.j] = True
        frac = (a != np.floor(a)).any(0)
        assert not (frac & used).any(), "a column that is read is no multiple of 1/256"
        # columns that are neither read nor multiples of 1/256 are compared by their change
        r = np.concatenate([parts[l](np.floor(a[i:i + 100]).astype(np.int64)) for i in range(0, len(a), 100)])
        d = (r - np.floor(a)) != (z - a)
        bad += int(d.sum())
        tot += d.size
        notint += int(frac.sum())
    print("real streams:", len(pos), "positions,", tot, "numbers behind six feed-forward parts, different from the exact integers:", bad, "; columns with finer fractions (never read):", notint)
