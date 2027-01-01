"""Tokens and final states of Lean's `M.step` against my emulator.   usage: python3 cmp_lean.py expect.pkl lean_out.txt"""
import pickle, sys
from collections import Counter
sys.path.insert(0, sys.path[0])
import emu
exp = {e["name"]: e for e in pickle.load(open(sys.argv[1], "rb"))}
T, S = {}, {}
for line in open(sys.argv[2]):
    f = line.split()
    if f and f[0] == "T":
        T[f[1]] = (f[2], [int(x) for x in f[3:] if x not in "|/"])
    elif f and f[0] == "S":
        S[f[1]] = (int(f[2]), int(f[3]), [int(v) for v in f[4:36]], dict(tuple(map(int, x.split(":"))) for x in f[36:]))
bad = Counter()
shown = 0
fam = Counter()
for n, e in exp.items():
    why, t = T[n]
    k = len(e["toks"])
    same = t[:k] == e["toks"] and (e["end"] in ("left the code memory", None) or (why == "stopped" and len(t) == k))
    a, c, regs, mem = S[n]
    if e["end"] not in ("left the code memory", None):
        st = regs == e["regs"] and all(mem.get(i) == v for i, v in e["mem"].items()) and (0x40000 + 4 * (a + c)) == e["pc"] and c == e["n"]
    else:
        st = True
    bad["tokens differ"] += not same
    bad["final state differs"] += not st
    for x in t:
        fam[emu.tname(x).split("(")[0]] += 1
    if not (same and st) and shown < 5:
        shown += 1
        i = next((i for i in range(min(len(t), k)) if t[i] != e["toks"][i]), min(len(t), k))
        print("DIFFERENT", n, e["end"], why, "at token", i, [emu.tname(x) for x in t[i:i + 4]], [emu.tname(x) for x in e["toks"][i:i + 4]], "states equal", st)
print("programs", len(exp), "tokens by M.step", sum(len(t) for _, t in T.values()), dict(bad), "; token families", dict(fam))
