"""The hypotheses of the theorem and its conclusion on the stored real streams of other programs (all supported instructions mixed: loads, stores, jumps,
divisions, digit operations, faults), at every position where the mark of one of the ten instructions stands in the stream.
Stored are the streams behind each layer; the stream in front of the feed-forward part of layer 4 is taken from the one behind layer 3 for the columns that
the attention part of layer 4 cannot write (rows of zeros in out_proj), and from the one behind layer 4 for operand and quotient columns (which its
feed-forward part does not write).  16 of the 32 columns of the third read port are overwritten there and cannot be seen.

usage: python3 check_stored_runs.py RUN_DIR LEAN_DIR"""
import glob, os, sys
from collections import Counter
import numpy as np
run, lean = sys.argv[1:3]
own, slot = {}, {}
for line in open(f"{lean}/tables.txt"):
    f = line.split("\t")
    if f[0] == "v":
        slot[int(f[1])] = int(f[2])
    else:
        own[int(f[1]), int(f[2])] = int(f[3])
ONE, ZERO, C40 = 0x3F80, 0, 0x5380
empty = [s for s in range(62, 1408) if own[10, s] == 4095]
new10 = {s for s in range(1408) if own[10, s] != own[9, s]}
early = [1] + [*range(120, 132)] + [*range(368, 434)] + [*range(521, 537)] + [*range(566, 650)] + [*range(761, 896)]
vis = [v for v in early if slot[v] not in new10] + [v for v in early if slot[v] in new10 and own[11, slot[v]] == v]
hid = [v for v in early if v not in set(vis)]
sg = lambda v: np.where(v >> 31 == 1, v - 2 ** 32, v)
names = {13: "add", 14: "sub", 15: "sll", 16: "slt", 17: "sltu", 18: "xor", 19: "srl", 20: "sra", 21: "or", 22: "and"}


def alu(u, a, b):
    s = b % 32
    M = 2 ** 32
    return np.select([u == k for k in range(13, 23)],
                     [(a + b) % M, (a - b) % M, (a << s) % M, (sg(a) < sg(b)).astype(np.int64), (a < b).astype(np.int64), a ^ b, a >> s, (sg(a) >> s) % M, a | b, a & b])


tot, per, bad, kinds = 0, Counter(), Counter(), Counter()
twomarks = 0
allpos = 0
for f in sorted(glob.glob(f"{run}/*.resid.npy")):
    X = np.load(f, mmap_mode="r")
    if X.ndim == 4:
        X = X[:, :, 0]
    assert X.shape[1:] == (11, 1408), X.shape
    x9, x11, x21 = np.array(X[:, 3]), np.array(X[:, 4]), np.array(X[:, 9])
    allpos += len(X)
    x10 = x9.copy()
    cols = [s for s in new10 if own[11, s] == own[10, s]]
    x10[:, cols] = x11[:, cols]
    mk = x10[:, [slot[566 + v] for v in range(59)]]
    act = (mk[:, 13:23] == ONE).any(1) & (x10[:, 0] == C40)
    i = np.nonzero(act)[0]
    if not len(i):
        continue
    x10, x21, mk = x10[i], x21[i], mk[i]
    u = 13 + (mk[:, 13:23] == ONE).argmax(1)
    bad["mark: another mark set too"] += int(((mk != 0).sum(1) != 1).sum())
    bad["cst"] += int((x10[:, :62] != C40).sum())
    bad["empty"] += int((x10[:, empty] != 0).sum())
    e = x10[:, [slot[v] for v in vis]]
    bad["rest: not 0 or 1"] += int(((e != ZERO) & (e != ONE)).sum())
    t = x21[:, [slot[2757 + k] for k in range(32)]]
    bad["text: not 0 or 1"] += int(((t != ZERO) & (t != ONE)).sum())
    w = 1 << np.arange(32, dtype=np.int64)
    A = ((x10[:, [slot[761 + k] for k in range(32)]] == ONE) * w).sum(1)
    Bb = ((x10[:, [slot[793 + k] for k in range(32)]] == ONE) * w).sum(1)
    r = alu(u, A, Bb)
    want = np.where((r[:, None] >> np.arange(32)) & 1 == 1, ONE, ZERO)
    bad["Shows: wrong result"] += int((x21[:, [slot[2881 + k] for k in range(32)]] != want).any(1).sum())
    tot += len(i)
    per.update(names[k] for k in u.tolist())
    kinds[os.path.basename(f).rstrip("0123456789.residnpy") or f] += len(i)
print("positions in the files", allpos, "; with a mark of the ten:", tot, dict(per))
print("by kind of program:", dict(kinds))
print("0/1 values checked:", len(vis), "of 314; not visible in the stored streams:", len(hid), "(values", min(hid), "to", max(hid), ")")
print("violations:", dict(bad))
