"""The model's tokens and final states against Lean's `M.step` and my emulator.   usage: python3 cmp_model.py expect.pkl lean_out.txt model.pkl progs.pkl"""
import pickle, sys
from collections import Counter
sys.path.insert(0, sys.path[0])
import emu
exp = {e["name"]: e for e in pickle.load(open(sys.argv[1], "rb"))}
M = pickle.load(open(sys.argv[3], "rb"))
P = {p["name"]: p for p in pickle.load(open(sys.argv[4], "rb"))}
T = {}
S = {}
for line in open(sys.argv[2]):
    f = line.split()
    if f and f[0] == "T":
        T[f[1]] = (f[2], [int(x) for x in f[3:] if x not in "|/"])
    elif f and f[0] == "S":
        S[f[1]] = ([int(v) for v in f[4:36]], dict(tuple(map(int, x.split(":"))) for x in f[36:]))
bad, n, kinds = Counter(), 0, Counter()
shown = 0
for r in M["res"]:
    why, t = T[r["name"]]
    e = exp[r["name"]]
    k = min(len(t), len(r["toks"]))
    n += k
    kind = r["name"].rstrip("0123456789_")
    kinds[kind] += k
    i = next((i for i in range(k) if t[i] != r["toks"][i]), None)
    ok = i is None and (len(t) == len(r["toks"]) or why in ("none", "limit") or not r["halted"])
    bad["start token"] += r["first"] != emu.BASE["GO"] or r["go"] != emu.BASE["GO"]
    bad["tokens: model against M.step"] += not ok
    q = min(len(e["toks"]), len(r["toks"]))
    j = next((j for j in range(q) if e["toks"][j] != r["toks"][j]), None)
    bad["tokens: model against my emulator (up to the end of the code memory)"] += j is not None or len(r["toks"]) < len(e["toks"])
    st = True
    if why == "stopped" and r["halted"]:
        regs, mem = S[r["name"]]
        ram = {i: v for i, v in P[r["name"]]["ram"].items() if v}
        ram.update(mem)
        ram = {i: v for i, v in ram.items() if v}
        st = all(v == regs for v in r["regs"]) and r["ram"] == ram
        bad["registers in the three register heads, or a word of the 8,192 in the memory heads"] += not st
        bad["(final states compared)"] += 1
    if (not ok or not st) and shown < 8:
        shown += 1
        i = k if i is None else i
        print("DIFFERENT", r["name"], "M:", why, "at token", i, "model", [emu.tname(x) if 0 <= x < 230324 else x for x in r["toks"][i:i + 5]], "M", [emu.tname(x) for x in t[i:i + 5]], "end by manual:", e["end"], "states", st)
print("programs", len(M["res"]), "tokens compared", n, dict(kinds))
print(dict(bad))
print("largest text column at machine tokens", M["text_mach"], "; at other tokens (id: value)", M["text_other"])
