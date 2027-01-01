"""Walk the terms of the export file from each of the twelve statements: which constants do they rest on, which of these are axioms?
usage: python3 -I walk.py ten.export"""
import json, sys
from collections import Counter

names, consts_of, sub = {0: ""}, {}, {}
decl, kinds = {}, Counter()
unknown = Counter()
levels = 0
for line in open(sys.argv[1]):
    o = json.loads(line)
    if "in" in o:
        k = "str" if "str" in o else "num"
        v = o[k]
        p = names[v["pre"]]
        names[o["in"]] = (p + "." if p else "") + str(v["str"] if k == "str" else v.get("i", v.get("num")))
    elif "il" in o:
        levels += 1
    elif "ie" in o:
        i = o["ie"]
        kind = next(k for k in o if k != "ie")
        v = o[kind]
        if kind == "const":
            consts_of[i], sub[i] = names[v["name"]], ()
        elif kind == "app":
            sub[i] = (v["fn"], v["arg"])
        elif kind in ("lam", "forallE"):
            sub[i] = (v["type"], v["body"])
        elif kind == "letE":
            sub[i] = (v["type"], v["value"], v["body"])
        elif kind == "proj":
            sub[i] = (v["struct"],)
            consts_of[i] = names[v["typeName"]]
        elif kind == "mdata":
            sub[i] = (v["expr"],)
        elif kind in ("natVal", "strVal", "bvar", "sort"):
            sub[i] = ()
        else:
            unknown[kind] += 1
    elif "meta" in o:
        print("export", o["meta"])
    else:
        kind = next(iter(o))
        v = o[kind]
        if kind == "inductive":
            for t in v["types"]:
                decl[names[t["name"]]] = ("inductive", [t["type"]], [names[c] for c in t["ctors"]], bool(t.get("isUnsafe")))
            for c in v["ctors"]:
                decl[names[c["name"]]] = ("constructor", [c["type"]], [names[c["induct"]]], bool(c.get("isUnsafe")))
            for r in v["recs"]:
                decl[names[r["name"]]] = ("recursor", [r["type"]] + [x["rhs"] for x in r["rules"]], [names[a] for a in r["all"]], bool(r.get("isUnsafe")))
        else:
            es = [v["type"]] + ([v["value"]] if "value" in v else [])
            safety = v.get("safety", "safe")
            decl[names[v["name"]]] = (kind, es, [], bool(v.get("isUnsafe")) or safety != "safe")
assert not unknown, unknown
kinds = Counter(d[0] for d in decl.values())
print("declarations in the file:", dict(kinds), "sum", len(decl))
memo = {}


def used(e):
    """constants of an expression (iterative, with memory)"""
    seen, st, out = set(), [e], set()
    while st:
        i = st.pop()
        if i in seen:
            continue
        seen.add(i)
        if i in consts_of:
            out.add(consts_of[i])
        st.extend(sub[i])
    return out


deps = {n: set().union(*[used(e) for e in d[1]], d[2]) for n, d in decl.items()}
bad = {x for s in deps.values() for x in s if x not in decl}
print("constants that are used but not declared in the file:", sorted(bad)[:10])
tops = ["Chip." + t for t in "ten_instructions add_right sub_right and_right or_right xor_right sll_right srl_right sra_right slt_right sltu_right run_exists".split()]
every = set()
for t in tops:
    seen, st = set(), [t]
    while st:
        n = st.pop()
        if n not in seen:
            seen.add(n)
            st.extend(deps[n])
    every |= seen
    print(t, "rests on", len(seen), "constants,", sum(n.startswith("Chip.") for n in seen), "of the project; axioms:", sorted(n for n in seen if decl[n][0] == "axiom"))
print("in all", len(every), "of", len(decl), "declarations; not safe or partial:", [n for n in every if decl[n][3]][:5])
print("opaque constants:", sorted(n for n in every if decl[n][0] == "opaque"))
sus = [n for n in decl if any(w in n for w in ("sorry", "ofReduce", "trustCompiler", "native", "Compiler", "unsafe", "implemented"))]
print("suspicious names anywhere in the file:", sus)
print("project constants that no statement reaches:", sorted(n for n in decl if n.startswith("Chip.") and n not in every)[:20])
print("theorems by library:", Counter(n.split(".")[0] if n.startswith("Chip") else "library" for n in every if decl[n][0] == "thm"))
