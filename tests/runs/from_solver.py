"""Program files of the search over all values (lines `pc HEX`, `n N`, `reg R HEX`, `code ADDRESS WORD`, `ram`, `rodata`) as program lines for run_real.py.

    python from_solver.py OUT.jsonl FILE.txt [...]"""
import json
import os
import sys

with open(sys.argv[1], "w") as f:
    for path in sys.argv[2:]:
        p = {"name": os.path.splitext(os.path.basename(path))[0], "regs": [0] * 32, "rom": {}, "ram": {}, "drom": {}, "max_tokens": 60}
        for line in open(path):
            w = line.split("#")[0].split()
            if not w:
                continue
            if w[0] == "pc":
                p["pc"] = int(w[1], 16)
            elif w[0] == "n":
                p["n"] = int(w[1])
            elif w[0] == "reg":
                p["regs"][int(w[1])] = int(w[2], 16)
            elif w[0] in ("code", "ram", "rodata"):
                key, base = {"code": ("rom", 0x40000), "ram": ("ram", 0), "rodata": ("drom", 0x20000)}[w[0]]
                p[key][str((int(w[1], 16) - base) // 4)] = [int(w[2], 16)]
            else:
                raise ValueError(line)
        f.write(json.dumps(p) + "\n")
