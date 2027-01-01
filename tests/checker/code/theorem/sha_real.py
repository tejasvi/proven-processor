"""The SHA-256 program on the published layers, one token at a time, greedy: messages of my own, all other memory and all registers random; tokens against my emulator, the last eight numbers that the
model writes against hashlib.   usage: python3 sha_real.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR sha256.words BATCH SEED"""
import hashlib, random, sys, time
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from real11 import Real, TOK0
import emu, rvhost
words = [int(x, 16) for x in open(sys.argv[4]).read().split()]
B, R = int(sys.argv[5]), random.Random(int(sys.argv[6]))
pr = [p for p in range(2, 312) if all(p % q for q in range(2, p))]


def root(n, k):
    lo, hi = 0, 1 << 41
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (m, hi) if m ** k <= n << 32 * k else (lo, m)
    return lo % 2 ** 32


const = [root(p, 3) for p in pr[:64]] + [root(p, 2) for p in pr[:8]]
r = Real(sys.argv[1])
ca = r.cache()
nxt = r.step(torch.full((B,), 248059), ca)
ps = []
for b in range(B):
    m = bytes(R.randrange(256) for _ in range(R.choice([0, 3, 20, 40, 54, 55]) if b else 55))
    blk = m + b"\x80" + bytes(55 - len(m)) + (8 * len(m)).to_bytes(8, "big")
    ram = np.array([R.getrandbits(32) for _ in range(8192)], dtype=np.int64)
    for i in range(16):
        ram[i] = int.from_bytes(blk[4 * i:4 * i + 4], "little")
    drom = np.array([R.getrandbits(32) for _ in range(32768)], dtype=np.int64)
    drom[:72] = const
    regs = [0] + [R.getrandbits(32) for _ in range(31)]
    rom = np.zeros(65536, dtype=np.int64)
    for i, w in enumerate(words):
        rom[i] = emu.packed(w, 0x40000 + 4 * i)
    S = rvhost.initial_states(regs, ram, rom, drom, 0)
    r.write(ca, b, [S[L] for L in range(11)])
    e = emu.Emu({i: w for i, w in enumerate(words)}, ram.tolist(), drom.tolist(), {}, regs, 0x40000, 0)
    ps.append((m, [emu.BASE["GO"]] + e.run(10 ** 6), e))
seen = []
t0 = time.time()
n = max(len(p[1]) for p in ps)
for t in range(n):
    seen.append(nxt.cpu().numpy())
    nxt = r.step(nxt, ca)
seen = np.stack(seen) - TOK0
for b, (m, want, e) in enumerate(ps):
    got = seen[:len(want), b].tolist()
    out, p = [], []
    for x in got:
        name = emu.tname(x) if x >= 0 else "text"
        f, v = name.split("(")[0], int(name.split("(")[1][:-1]) if "(" in name else 0
        if f == "V":
            p.append(v)
            continue
        if f == "F0":
            out.append(emu.sx(v, 15) % 2 ** 32)
        elif f == "F1":
            out.append(emu.sx(p[0] + (v << 15), 30) % 2 ** 32)
        elif f == "F2":
            out.append((p[0] + (p[1] << 15) + (v << 30)) % 2 ** 32)
        p = []
    d = "".join("%08x" % x for x in out[-8:])
    print("message of", len(m), "bytes", m.hex()[:24], "; tokens", len(got), "as my emulator says:", got == want, "; last eight numbers", d, "hashlib", hashlib.sha256(m).hexdigest(), "equal:", d == hashlib.sha256(m).hexdigest(), flush=True)
print("seconds", round(time.time() - t0))
