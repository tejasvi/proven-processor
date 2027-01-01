"""The recorded program once more as plain instruction words and memory words, and the machine state after every instruction by my emulator.
usage: python3 raw_program.py streams2.py RUN_CODE_DIR OUT.txt SEED"""
import sys
code, rundir, out, seed = sys.argv[1:5]
sys.path.insert(0, rundir)
src = open(code).read().split("r = Real(")[0].replace("import torch\n", "").replace("from real11 import Real, TOK0\n", "").replace("import emu, rvhost", "import emu")
src = src.replace("sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])\n", "")
sys.argv = [code, "m", "h", "r", "/tmp/unused", seed, "34"]
src = src.replace("os.makedirs(out, exist_ok=True)", "")
g = {}
o2 = out
exec(src, g)
emu, rom, ram, drom, text, regs, start, n0 = (g[k] for k in ("emu", "rom", "ram", "drom", "text", "regs", "start", "n0"))
e = emu.Emu(rom, ram.tolist(), drom.tolist(), text, regs, 0x40000 + 4 * start, n0)
with open(o2, "w") as f:
    f.write(f"P {0x40000 + 4 * start}\nG {' '.join(map(str, regs))}\n")
    for i, w in rom.items():
        f.write(f"I {i} {w}\n")
    for c, a in (("M", ram), ("D", drom)):
        for i, w in enumerate(a.tolist()):
            if w:
                f.write(f"{c} {i} {w}\n")
    k = 0
    while e.end is None:
        t = e.record()
        if emu.tname(t[0])[0] == "R":
            continue
        if e.end is None:
            k += 1
            f.write(f"S {k} {e.pc} {' '.join(map(str, e.x))} {' '.join(f'{i}:{v}' for i, v in sorted(e.mem.items()))}\n")
        else:
            f.write(f"F {k + 1} {emu.CAUSE.get(e.end)} {e.pc}\n")
print("instructions", k, "end", e.end)
