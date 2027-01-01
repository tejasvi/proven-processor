"""Compare the host side (rvhost.py) with the original project's own reference code and with the weights' layout.

    python check_host.py AUTHOR_DIR circuit.npz

A cross-check only: nothing in the comparison of circuit and model uses the original code."""
import random
import sys

import numpy as np

import rvhost as R

sys.path.insert(0, sys.argv[1])
from chipformer.rv import ref, spec  # noqa: E402

rng = random.Random(1)
bad = 0


def words():
    ops = [0x37, 0x17, 0x6F, 0x67, 0x63, 0x03, 0x23, 0x13, 0x33, 0x73, 0x0F, 0x0B, 0x2B]
    for op in ops:
        for _ in range(60000 if op in (0x33, 0x13, 0x73) else 15000):
            w = rng.getrandbits(32) & ~127 | op
            if op in (0x33, 0x0B, 0x13) and rng.random() < 0.8:
                w = w & 0x01FFFFFF | rng.choice([0, 1, 16, 32]) << 25
            if op == 0x73 and rng.random() < 0.8:
                w = rng.choice([0xC00, 0xC01, 0xC02, 0xC80, 0xC81, 0xC82, 0xF14, 0x301, 0x300, 0xC03]) << 20 | rng.choice([0, 0, 0, 5]) << 15 \
                    | rng.randrange(8) << 12 | rng.randrange(32) << 7 | 0x73
            yield w
    for _ in range(200000):
        yield rng.getrandbits(32)
    yield from (0, 0x73, 0x100073, 0xFFFFFFFF, 0x13, 0x10500073, 0x30200073)


n = 0
for w in words():
    pc = 0x40000 + 4 * rng.choice([0, 1, 65535, 65534, rng.randrange(65536), rng.randrange(65536)])
    n += 1
    if R.rom_word(w, pc) != ref.rom_word(w, pc):
        bad += 1
        if bad < 10:
            print("rom_word differs", hex(w), hex(pc), R.decode(w), ref.decode(w))
print("rom_word compared on", n, "words, differences", bad)
fam = 0
for t in range(R.N_TOK):
    f, p = R.split(t)
    if (f, p) != spec.family(t):
        fam += 1
print("token table: differences", fam)
# value columns of the registers: the first column of each bit
z = np.load(sys.argv[2])
p, c, v = z["L4.out.ptr"], z["L4.out.col"], z["L4.out.val"]
row = np.repeat(np.arange(len(p) - 1), np.diff(p))
for port in (0, 2, 4):
    m = c // 128 == port
    to = {int(a) % 128: int(b) for a, b in zip(c[m], row[m])}
    firsts, seen = [], []
    for col in sorted(to):
        if to[col] not in seen:
            seen.append(to[col])
            firsts.append(col)
    print("register port", port // 2, "first columns agree:", firsts == R.REG_COL, "columns", len(to))
