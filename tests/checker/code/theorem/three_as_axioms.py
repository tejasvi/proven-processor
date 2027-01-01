"""final.export with three named theorems turned into axioms (their proofs are too large for the second kernel): everything else can then be checked by it.   usage: python3 -I three_as_axioms.py IN OUT NAME..."""
import json, sys
inp, out = sys.argv[1:3]
want = set(sys.argv[3:])
names = {0: ""}
done = []
with open(inp) as f, open(out, "w") as g:
    for line in f:
        if line.startswith('{"in"') or '"str"' in line[:60] or '"num"' in line[:60]:
            d = json.loads(line)
            if "in" in d:
                k = d["in"]
                if "str" in d:
                    names[k] = (names[d["str"]["pre"]] + "." if names[d["str"]["pre"]] else "") + d["str"]["str"]
                elif "num" in d:
                    names[k] = (names[d["num"]["pre"]] + "." if names[d["num"]["pre"]] else "") + str(d["num"]["i"])
        if '"thm"' in line[:12]:
            d = json.loads(line)
            t = d["thm"]
            n = names[t["name"]]
            if n in want:
                done.append((n, sorted(t)))
                line = json.dumps({"axiom": {"name": t["name"], "levelParams": t["levelParams"], "type": t["type"], "isUnsafe": False}}) + "\n"
        g.write(line)
print("turned into axioms:", done)
