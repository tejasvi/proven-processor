"""Is the meaning of a statement the same in two export files?  Every constant that the statement uses (types and definitions, never proofs) gets a hash of its type and
value that does not depend on numbering; the two sets are compared.   usage: python3 same_meaning.py OLD.export NEW.export NAME..."""
import hashlib, json, sys
sys.setrecursionlimit(1000000)


def load(path):
    names, ex, decl = {0: ""}, {}, {}
    lev = {0: "0"}
    for line in open(path):
        o = json.loads(line)
        if "in" in o:
            k = "str" if "str" in o else "num"
            v = o[k]
            p = names[v["pre"]]
            names[o["in"]] = (p + "." if p else "") + str(v["str"] if k == "str" else v.get("i", v.get("num")))
        elif "il" in o:
            k = next(x for x in o if x != "il")
            v = o[k]
            lev[o["il"]] = f"S({lev[v]})" if k == "succ" else f"{k}({lev[v[0]]},{lev[v[1]]})" if k in ("max", "imax") else f"P({names[v]})"
        elif "ie" in o:
            k = next(x for x in o if x != "ie")
            v = o[k]
            used = set()
            if k == "const":
                s = f"c {names[v['name']]} {[lev[u] for u in v['us']]}"
                used = {names[v["name"]]}
            elif k == "app":
                s, used = f"a {ex[v['fn']][0]} {ex[v['arg']][0]}", None
                parts = (v["fn"], v["arg"])
            elif k in ("lam", "forallE"):
                s, used = f"{k} {ex[v['type']][0]} {ex[v['body']][0]}", None
                parts = (v["type"], v["body"])
            elif k == "letE":
                s, used = f"l {ex[v['type']][0]} {ex[v['value']][0]} {ex[v['body']][0]}", None
                parts = (v["type"], v["value"], v["body"])
            elif k == "proj":
                s, used = f"p {names[v['typeName']]} {v['idx']} {ex[v['struct']][0]}", None
                parts = (v["struct"],)
            elif k == "sort":
                s = f"s {lev[v]}"
            else:
                s = f"{k} {v}"
            sub = () if used is not None else parts
            ex[o["ie"]] = (hashlib.sha256(s.encode()).hexdigest()[:24], used or set(), sub, names[v["typeName"]] if k == "proj" else None)
        elif "meta" not in o:
            k = next(iter(o))
            v = o[k]
            if k == "inductive":
                for t in v["types"]:
                    decl[names[t["name"]]] = ("inductive", [t["type"]], [names[c] for c in t["ctors"]])
                for c in v["ctors"]:
                    decl[names[c["name"]]] = ("constructor", [c["type"]], [names[c["induct"]]])
                for r in v["recs"]:
                    decl[names[r["name"]]] = ("recursor", [r["type"]] + [x["rhs"] for x in r["rules"]], [names[a] for a in r["all"]])
            else:
                decl[names[v["name"]]] = (k, [v["type"]] + ([v["value"]] if "value" in v else []), [])

    def used(e):
        seen, st, out = set(), [e], set()
        while st:
            i = st.pop()
            if i in seen:
                continue
            seen.add(i)
            h, u, sub, pr = ex[i]
            out |= u
            if pr:
                out.add(pr)
            st.extend(sub)
        return out

    def meaning(t):
        seen, st = {}, [t]
        while st:
            n = st.pop()
            if n in seen:
                continue
            k, es, more = decl[n]
            es = es[:1] if k == "thm" else es
            seen[n] = (k, tuple(ex[e][0] for e in es))
            for e in es:
                st.extend(used(e))
            st.extend(more)
        return seen
    return meaning


A, B = load(sys.argv[1]), load(sys.argv[2])
for t in sys.argv[3:]:
    a, b = A(t), B(t)
    ch = sorted(n for n in a if n in b and a[n] != b[n])
    print(t, ": constants in its meaning", len(a), "and", len(b), "; only in the first:", sorted(set(a) - set(b))[:8], "; only in the second:", sorted(set(b) - set(a))[:8], "; changed:", ch[:12])
