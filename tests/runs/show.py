"""Print the tokens of a kept run in words, beside what the emulator says.   python show.py MODEL_DIR PROGRAMS.jsonl RUN_DIR NAME [first last]"""
import json
import os
import sys

import numpy as np

import rvhost as R
from run_common import CLOSE, emulator

model, progs, run, name = sys.argv[1:5]
p = next(q for q in map(json.loads, open(progs)) if q["name"] == name)
ids = np.load(os.path.join(run, name + ".npz"))["ids"]
pre = len(p.get("prefix", [CLOSE])) + len(p.get("after", []))
pr = json.load(open(os.path.join(model, "chipformer.json")))["printable"]
cpu = emulator(p, pr)
want = [("text", x[1]) if isinstance(x, tuple) else x for x in cpu.run(len(ids) + 40)]


def nm(t):
    return f"text {t}" if t < R.TOK0 else R.name(t - R.TOK0)


a, b = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, len(ids) - pre)
print("position  model            emulator")
for i in range(a, b):
    w = want[i] if i < len(want) else None
    wn = "-" if w is None else f"text {w[1]}" if isinstance(w, tuple) else R.name(w)
    g = nm(int(ids[pre + i]))
    print(f"{i:6d}    {g:16s} {wn:16s}{'' if g == wn else '   <-- differs'}")
print("emulator:", cpu.steps, "instructions, fault", cpu.fault, "edge", cpu.edge)
