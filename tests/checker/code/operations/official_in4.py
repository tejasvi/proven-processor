"""Input for the official model with four memory regions: the text buffer, 0x8000 to 0x87FF, can be read.  All my older programs (they have run on the published layers with the tokens of my emulator), now with their loads from the
text buffer, and new programs that load at every edge of it: every width, first and last word, misaligned, the RAM below, stores into it and jumps into it (both are faults).  Beside them my emulator's state after every instruction.
A comparison ends in front of a load from 0x8800 to 0x8FFF, which the theorem leaves out.   usage: python3 official_in4.py RUN_CODE_DIR OUT_DIR PARTS NEW SEED [PROGS.pkl...]"""
import pickle, random, sys
sys.path.insert(0, sys.argv[1])
import emu
from emu import asm as A
out, parts, N, R = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), random.Random(int(sys.argv[5]))
fs = [open(f"{out}/off_{i}.txt", "w") for i in range(parts)]
ends, tl, n = {}, {}, 0


def write(name, pc0, regs, raw, ram, drom, text, n0, limit):
    global n
    f = fs[n % parts]
    n += 1
    f.write(f"P {pc0} {name}\nG {' '.join(map(str, regs))}\n")
    for c, d in (("I", raw), ("M", ram), ("D", drom), ("Q", text)):
        for i, w in d.items():
            if w:
                f.write(f"{c} {i} {w}\n")
    e = emu.Emu(raw, ram, drom, text, regs, pc0, n0)
    k, why = 0, None
    while e.end is None and k < limit:
        if e.n != 63 and emu.inside(e.pc):
            op, rd, r1, r2, imm = emu.dec(raw.get((e.pc - 0x40000) // 4, 0))
            if op is None:
                e.end = "illegal"
                break
            if op in emu.F3L:
                a = (e.x[r1] + imm) % 2 ** 32
                s = 1 << (emu.F3L[op] & 3)
                if 0x8800 <= a < 0x9000 and a % s == 0:
                    why = "the empty half page"
                    break
                if 0x8000 <= a < 0x8800:
                    q = op + (" misaligned" if a % s else " first word" if a < 0x8004 else " last word" if a >= 0x87FC else "")
                    tl[q] = tl.get(q, 0) + 1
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


for g in sys.argv[6:]:
    for p in pickle.load(open(g, "rb")):
        write(p["name"], 0x40000 + 4 * p["start"], p["regs"], p["raw"], p["ram"], p["drom"], p["text"], p["n0"], 900)
old = n
for q in range(N):
    start = R.randrange(100, 65000)
    regs = [0] + [R.choice([R.getrandbits(32), R.getrandbits(R.randrange(1, 32)), 0x80000000, 0xFFFFFFFF, 0]) for _ in range(31)]
    regs[1], regs[2], regs[3], regs[4] = 0x8000, 0x87F0, 0x7FF0, 0x8400
    w = []
    for _ in range(40):
        c = R.random()
        if c < 0.55:
            op = R.choice(["lb", "lh", "lw", "lbu", "lhu"]); s = 1 << (emu.F3L[op] & 3)
            b = R.choice([1, 2, 2, 3, 4, 4])
            o = R.randrange(0, 64) if b == 1 else R.randrange(0, 16) if b == 2 else R.randrange(0, 32) if b == 3 else R.randrange(-1024, 1024)
            if R.random() < 0.985:
                o -= o % s
            w.append(A(op, R.randrange(5, 32), o, b))
        elif c < 0.75:
            w.append(A(R.choice([*emu.F3R, *emu.F3M]), R.randrange(5, 32), R.randrange(32), R.randrange(32)))
        elif c < 0.87:
            w.append(A(R.choice([*emu.F3I]), R.randrange(5, 32), R.randrange(32), R.randrange(-2048, 2048)))
        elif c < 0.97:
            w.append(A(R.choice(["sb", "sh", "sw"]), R.randrange(32), 4 * R.randrange(20), 0))
        else:
            w.append(A(R.choice([*emu.F3B]), R.randrange(32), R.randrange(32), 4))
    w.append(R.choice([0, A("sw", 5, 0, 1), A("sb", 6, 15, 2), A("sh", 7, 14, 2), A("jalr", 5, 1, 0), A("lw", 5, 16, 2), A("lw", 5, 2, 1), A("lb", 5, -1, 1), A("sw", 5, 12, 3), A("sw", 5, 16, 3)]))
    w.append(0)
    raw = {start + i: x for i, x in enumerate(w)}
    ram, drom = {R.randrange(8192): R.getrandbits(32) for _ in range(200)}, {R.randrange(32768): R.getrandbits(32) for _ in range(50)}
    for i in range(8180, 8192):
        ram[i] = R.getrandbits(32)
    text = {i: R.getrandbits(32) for i in range(4, 324)}         # rows 1 to 80; the host keeps the others 0
    write(f"text{q}", 0x40000 + 4 * start, regs, raw, ram, drom, text, 0, 200)
for f in fs:
    f.close()
print("programs", n, "(older ones", old, ") ends", ends)
print("loads from the text buffer", dict(sorted(tl.items())), "in all", sum(tl.values()))
