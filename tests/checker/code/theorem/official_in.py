"""All my own programs (they have run on the published model with the tokens of my emulator) as input for the official model: plain words, memories, and my emulator's machine state after every
instruction.  A comparison ends in front of a load from the text buffer, which the official memory map does not have, and behind the last word of the code memory.
usage: python3 official_in.py RUN_CODE_DIR OUT_DIR PARTS PROGS.pkl..."""
import pickle, sys
sys.path.insert(0, sys.argv[1])
import emu
out, parts = sys.argv[2], int(sys.argv[3])
fs = [open(f"{out}/off_{i}.txt", "w") for i in range(parts)]
n = 0
ends = {}
for g in sys.argv[4:]:
    for p in pickle.load(open(g, "rb")):
        f = fs[n % parts]
        n += 1
        pc0 = 0x40000 + 4 * p["start"]
        f.write(f"P {pc0} {p['name']}\nG {' '.join(map(str, p['regs']))}\n")
        for i, w in p["raw"].items():
            f.write(f"I {i} {w}\n")
        for c, k in (("M", "ram"), ("D", "drom")):
            for i, w in p[k].items():
                if w:
                    f.write(f"{c} {i} {w}\n")
        e = emu.Emu(p["raw"], p["ram"], p["drom"], p["text"], p["regs"], pc0, p["n0"])
        k = 0
        why = None
        while e.end is None and k < 900:
            if e.n != 63 and emu.inside(e.pc):
                op, rd, r1, r2, imm = emu.dec(p["raw"].get((e.pc - 0x40000) // 4, 0))
                if op in emu.F3L and 0x8000 <= (e.x[r1] + imm) % 2 ** 32 < 0x8800:
                    why = "text"
                    break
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
print("programs", n, "ends", ends)
