"""Turn the named circuit into a flat text file for exact.cpp.      usage: compile_circuit.py NAMED_DIR OUT.txt"""
import json
import re
import sys
from fractions import Fraction

named, out = sys.argv[1:3]
rows = [ln.split("\t") for ln in open(f"{named}/values.tsv").read().split("\n")[1:] if ln]
n_val = len(rows)
FAMS = "V F0 F1 F2 J R BYTE FLT HEX QS QD BD NT ST0 ST1 SS0 SS1 HALT GO SC".split()
forms, order = {}, []


def flt(x):
    f = Fraction(x)
    v = float(f)
    assert Fraction(v) == f
    return repr(v)


def form(s):
    if s not in forms:
        forms[s] = len(order)
        order.append(s)
    return forms[s]


body = []
units = {}
for ln in open(f"{named}/units.tsv").read().split("\n")[1:]:
    if ln:
        L, u, node, role, o, co, a, b = ln.split("\t")
        if role in ("def", "add"):
            units.setdefault(int(L), []).append((o, flt(co), form(a), form(b), int(bool(re.match(r"(n|j|v|cap)>\d", node)))))
heads = {}
for ln in open(f"{named}/heads.jsonl"):
    h = json.loads(ln)
    heads.setdefault(h["layer"], []).append(h)


def chans(c):
    s = [str(len(c))]
    for i, (f, taps) in c.items():
        s.append(" ".join([i, str(form(f)), *map(flt, taps)]))
    return "\n".join(s)


for L in range(11):
    for h in heads.get(L, []):
        body.append(f"HEAD {2 * L + 1} {h['name']} {h['rows']} {len(h['value_heads'])}")
        body.append(chans(h["q"]))
        body.append(chans(h["k"]))
        for v in h["value_heads"]:
            body.append(chans(v["v"]))
            body.append(f"{form(v['a'])} {-1 if v['beta'] is None else form(v['beta'])}")
            body.append(str(len(v["z"])))
            body += [f"{i} {form(f)}" for i, f in v["z"].items()]
            body.append(str(len(v["out"])))
            body += [f"{c} {d} {flt(w)}" for c, d, w in v["out"]]
    body.append(f"FFN {2 * L + 2} {len(units.get(L, []))}")
    body += [" ".join(map(str, u)) for u in units.get(L, [])]
tok = []
for i, name, kind, *_ in rows:
    if kind != "token":
        continue
    if name[:2] == "is" and name[2:] in FAMS:
        d = ("fam", FAMS.index(name[2:]), 0)
    elif (m := re.fullmatch(r"(\w+)\.b(\d+)", name)) and m[1] in FAMS:
        d = ("pay", FAMS.index(m[1]), m[2])
    elif m := re.fullmatch(r"digit==(\d)", name):
        d = ("digit", m[1], 0)
    elif m := re.fullmatch(r"code(\d+)", name):
        d = ("code", m[1], 0)
    elif m := re.fullmatch(r"tb(\d+)\.b(\d+)", name):
        d = ("tb", m[1], m[2])
    elif name in ("is_text", "mu", "tau", "isTCO", "isTCC"):
        d = (name, 0, 0)
    else:
        assert "[" in name, name
        d = ("zero", 0, 0)
    tok.append(" ".join(map(str, (i, *d))))
with open(out, "w") as f:
    f.write(f"VALUES {n_val}\n")
    f.write("".join(f"{r[1]}\n" for r in rows))
    f.write(f"FORMS {len(order)}\n")
    for s in order:
        t = [x.split(":") for x in s.split()]
        f.write(" ".join([str(len(t))] + [f"{i} {flt(w)}" for i, w in t]) + "\n")
    f.write(f"TOKENVALUES {len(tok)}\n" + "\n".join(tok) + "\n")
    f.write("\n".join(body) + "\nEND\n")
print("forms", len(order), "values", n_val)
