"""Embedding rows from the raw bytes: a sample of machine tokens for the Lean check of `feat`, all machine tokens against a plain reading of its definition,
and the text rows against `Before`.   usage: python3 -I rows.py MODEL_DIR LEAN_TABLES OUT.txt"""
import json, os, random, struct, sys
import numpy as np
model, tables, out = sys.argv[1:4]
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            h = json.loads(f.read(n)).get("model.embed_tokens.weight")
        if h:
            E = np.memmap(p, dtype="<u2", mode="r", offset=8 + n + h["data_offsets"][0], shape=tuple(h["shape"]))
            break
num = lambda a: (np.asarray(a, dtype=np.uint32) << 16).view(np.float32).astype(np.float64)
own, slot = {}, {}
for line in open(tables):
    f = line.split("\t")
    if f[0] == "v":
        slot[int(f[1])] = int(f[2])
    elif int(f[1]) == 1:
        own[int(f[2])] = int(f[3])
FAM = [32768, 32768, 32768, 4, 65536, 65536, 512, 8, 16, 16, 128, 256, 1, 1, 1, 1, 1, 1, 1, 1]
T0 = 248320
fam = np.repeat(np.arange(20), FAM)
pay = np.concatenate([np.arange(s) for s in FAM])
N = len(fam)
assert N == 230324
bit = lambda a, i: (a >> i) & 1
# a plain reading of `feat`: value -> column of numbers over all tokens
want = {}
for v in range(1, 21):
    want[v] = fam == v - 1
for lo, n, f in ((21, 15, 0), (36, 15, 1), (51, 15, 2), (66, 2, 3), (68, 16, 4), (84, 16, 5), (100, 9, 6), (109, 7, 10), (116, 8, 11)):
    for i in range(n):
        want[lo + i] = (fam == f) & (bit(pay, i) == 1)
for k in range(8):
    want[124 + k] = ((fam == 9) & (pay == k)) | ((fam == 10) & (pay // 16 + 1 == k))
for i in range(5):
    want[132 + i] = 128.0 * (2 * bit(fam, i) - 1)
for i in range(16):
    want[137 + i] = 128.0 * (2 * bit(pay, i) - 1)
want[154], want[155] = np.ones(N), -np.ones(N)
bad = tot = 0
for a in range(0, N, 8192):
    m = num(E[T0 + a:T0 + min(N, a + 8192), 2560:])
    w = np.zeros_like(m)
    w[:, :62] = 2.0 ** 40
    for s in range(62, 1408):
        if own[s] in want:
            w[:, s] = want[own[s]][a:a + len(m)]
    bad += int((m != w).sum())
    tot += m.size
print("all machine rows against a plain reading of feat:", tot, "numbers,", bad, "different")
# text rows and Before
ok = tot = 0
worst = []
for a in range(0, E.shape[0], 8192):
    ids = np.arange(a, min(a + 8192, E.shape[0]))
    k = (ids < T0) | (ids >= T0 + N)
    if not k.any():
        continue
    m = num(E[ids[k], 2560:])
    g = lambda v: m[:, slot[v]]
    good = (m[:, :62] == 2.0 ** 40).all(1)
    for i in range(15):
        good &= g(21 + i) <= g(1)
    for v in (1, 3, 4, 16, 17):
        good &= g(v) >= 0
    ok += int(good.sum())
    tot += len(m)
    worst += ids[k][~good].tolist()
print("rows that are not machine tokens:", tot, "; meet Before and hold the constants:", ok, "; others:", worst[:3], "...", worst[-1:], len(worst))
z = num(E[worst, :]) if worst else np.zeros(1)
print("   these others are rows of zeros:", bool((z == 0).all()))
r = random.Random(1)
sample = [i for i in range(N) if FAM[fam[i]] <= 512]
first = np.cumsum([0] + FAM)
for f in (0, 1, 2, 4, 5):
    sample += [first[f] + q for q in [0, 1, 2, 3, FAM[f] - 1, FAM[f] - 2, *[1 << b for b in range(15)], *[r.randrange(FAM[f]) for _ in range(400)]]]
with open(out, "w") as g:
    for i in sorted(set(int(x) for x in sample)):
        row = num(E[T0 + i, 2560:])
        c = np.nonzero(row)[0]
        g.write(f"{fam[i]} {pay[i]} " + " ".join(f"{s}:{int(row[s])}" for s in c) + "\n")
        assert (row[c] == np.round(row[c])).all()
print("sample for Lean", len(set(sample)))
