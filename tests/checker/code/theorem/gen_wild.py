"""Programs of words that no decoder writes: the theorem speaks of every table of words whose operation is covered, so the other 25 bits are random here.
The code memory is a table of 512 random words, repeated 128 times; data memory and read-only data are tables of 64 words, repeated.
usage: python3 gen_wild.py OUT_DIR SEED N"""
import os, pickle, random, sys
out, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
os.makedirs(out, exist_ok=True)
R = random.Random(seed)
ALU = [1, 2, *range(4, 23), *range(42, 53), 41]
MEM = [*range(23, 31)]
JMP = [*range(31, 39)]
EDGE = [0, 1, 2, 31, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x4000, 0x3FFF, 0x20000000, 0x40000, 0x7FFFC, 0x20000, 0x8010]
f = open(f"{out}/lean_in.txt", "w")
progs = []
for i in range(N):
    calm = R.random() < 0.7
    rom = []
    for _ in range(512):
        c = R.random()
        op = R.choice(ALU) if c < (0.93 if calm else 0.7) else R.choice(JMP) if c < (0.985 if calm else 0.85) else R.choice(MEM) if c < 0.997 else R.choice([0, 40])
        w = R.getrandbits(32) & ~127 | op
        if op in MEM and R.random() < 0.6:                         # often a base register that points into a memory (x1 to x3) and a small offset
            w = w & 0xFF0007FF & ~(7 << 24) & ~(0x78 << 0) | op | (R.choice([1, 2, 3]) << 3) << 16 | R.randrange(32) << 11
        rom.append(w)
    regs = [0] + [R.choice(EDGE) if R.random() < 0.3 else R.getrandbits(32) for _ in range(31)]
    ram, drom = [R.getrandbits(32) if R.random() < 0.8 else 0 for _ in range(64)], [R.getrandbits(32) for _ in range(64)]
    regs[1], regs[2], regs[3] = 4 * R.randrange(8100), 0x20000 + 4 * R.randrange(32000), 0x100
    anchor, n = R.randrange(65536), R.choice([0, 0, 0, 7, 62, 63])
    name = f"wild{seed}_{i:03d}"
    f.write(f"P {name} {anchor} {n} 320\nG {' '.join(map(str, regs))}\n")
    for t, v in (("rom", rom), ("ram", ram), ("drom", drom)):
        f.write(f"T {t} {' '.join(map(str, v))}\n")
    f.write("E\n")
    progs.append(dict(name=name, regs=regs, start=anchor + n, n0=n, rom_t=rom, ram_t=ram, drom_t=drom))
pickle.dump(progs, open(f"{out}/progs.pkl", "wb"))
print("programs", N)
