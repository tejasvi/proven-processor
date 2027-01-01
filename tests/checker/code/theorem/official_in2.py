"""Programs with `fence.i` in all its encodings between random instructions of every kind, as input for the official model with the module Zifencei, with my emulator's states (`fence.i` does nothing).
Every program ends with a word drawn at random from all 2^32 (or an illegal one).   usage: python3 official_in2.py RUN_CODE_DIR OUT_DIR PARTS PROGRAMS SEED"""
import random, sys
sys.path.insert(0, sys.argv[1])
import emu
from emu import asm as A
out, parts, N, seed = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
R = random.Random(seed)
fencei = lambda: 0x0F | 1 << 12 | R.getrandbits(5) << 7 | R.getrandbits(17) << 15
reg = lambda: R.randrange(32)
old = emu.dec
emu.dec = lambda w: ("fence", 0, 0, 0, 0) if w & 0x7F == 0x0F and w >> 12 & 7 == 1 else old(w)
fs = [open(f"{out}/off_{i}.txt", "w") for i in range(parts)]
ends, kinds = {}, {}
for n in range(N):
    f = fs[n % parts]
    start = R.randrange(100, 65000)
    regs = [0] + [R.choice([R.getrandbits(32), R.getrandbits(R.randrange(1, 32)), 0x80000000, 0xFFFFFFFF, 0]) for _ in range(31)]
    regs[1], regs[2] = 4 * R.randrange(8000), 0x20000 + 4 * R.randrange(32000)
    w = []
    for _ in range(60):
        c = R.random()
        if c < 0.3:
            w.append(fencei())
        elif c < 0.6:
            k = R.choice([*emu.F3R, *emu.F3M])
            w.append(A(k, R.randrange(3, 32), reg(), reg()))
        elif c < 0.75:
            w.append(A(R.choice([*emu.F3I]), R.randrange(3, 32), reg(), R.randrange(-2048, 2048)))
        elif c < 0.85:
            w.append(A(R.choice(["lb", "lh", "lw", "lbu", "lhu"]), R.randrange(3, 32), 4 * R.randrange(20), R.choice([1, 2])))
        elif c < 0.95:
            w.append(A(R.choice(["sb", "sh", "sw"]), reg(), 4 * R.randrange(20), 1))
        else:
            w.append(A(R.choice([*emu.F3B]), reg(), reg(), 4))
    last = R.getrandbits(32)
    while last & 0x7F in (0x0B, 0x2B) or last & 0x7F == 0x0F and last >> 12 & 7 > 1 or last & 0x7F == 0x73:
        last = R.getrandbits(32)                       # not one of the words of `Own`, not ecall, mret, wfi
    if R.random() < 0.5:
        last = last & ~0x7F | R.choice([0x33, 0x13, 0x03, 0x23, 0x63, 0x67, 0x0F])
        if last & 0x7F == 0x0F:
            last &= ~(6 << 12)
    w.append(last)
    w.append(0)
    raw = {start + i: x for i, x in enumerate(w)}
    ram, drom = {R.randrange(8192): R.getrandbits(32) for _ in range(300)}, {R.randrange(32768): R.getrandbits(32) for _ in range(300)}
    pc0 = 0x40000 + 4 * start
    f.write(f"P {pc0} fencei{n}\nG {' '.join(map(str, regs))}\n")
    for c, d in (("I", raw), ("M", ram), ("D", drom)):
        for i, v in d.items():
            f.write(f"{c} {i} {v}\n")
    e = emu.Emu(raw, ram, drom, {}, regs, pc0, 0)
    k, why = 0, None
    while e.end is None and k < 200:
        if e.n != 63 and emu.inside(e.pc):
            word = raw.get((e.pc - 0x40000) // 4, 0)
            op, rd, r1, r2, imm = emu.dec(word)
            if op is None:
                e.end = "illegal"                      # my emulator lists the base set, M and Zba; every other word outside `Own` is illegal
                break
            if op in emu.F3L and 0x8000 <= (e.x[r1] + imm) % 2 ** 32 < 0x8800:
                why = "text"
                break
            kinds["fence.i" if op == "fence" and word >> 12 & 7 == 1 else op] = kinds.get("fence.i" if op == "fence" and word >> 12 & 7 == 1 else op, 0) + 1
        t = e.record()
        if t and emu.tname(t[0])[0] == "R":
            continue
        if e.end is None:
            k += 1
            f.write(f"S {k} {e.pc} {' '.join(map(str, e.x))} {' '.join(f'{i}:{v}' for i, v in sorted(e.mem.items()))}\n")
    why = why or e.end or "limit"
    ends[why] = ends.get(why, 0) + 1
    if why in emu.CAUSE:
        f.write(f"F {k + 1} {emu.CAUSE[why]} {e.pc}\n")
    f.write("E\n")
for f in fs:
    f.close()
print("programs", N, "ends", ends, "instructions", dict(sorted(kinds.items())))
