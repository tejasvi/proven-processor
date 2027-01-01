"""Every definition that the meaning of a statement uses, never following proofs.   usage: python3 statement_base.py main.export"""
import contextlib, io, re, sys
src = open(__file__.replace("statement_base.py", "walk.py")).read()
sys.argv = ["walk.py", sys.argv[1]]
with contextlib.redirect_stdout(io.StringIO()):
    exec(src)
ty = {n: used(d[1][0]) for n, d in decl.items()}
for t in ("Chip.model_runs_program", "Chip.model_says_next", "Chip.greedy_exists"):
    seen, st = set(), [t]
    while st:
        n = st.pop()
        if n in seen:
            continue
        seen.add(n)
        st.extend(ty[n] if decl[n][0] == "thm" or n == t else deps[n])
    proj = sorted(n for n in seen if n.startswith("Chip.") and n != t)
    data = [n for n in proj if n.startswith("Chip.Data.")]
    other = [n for n in proj if not n.startswith("Chip.Data.") and not re.search(r"\.(rec|casesOn|recOn|brecOn|below|noConfusion|noConfusionType|_f|match_\d+|mk|go)$|\._|match_|\.proof_", n)]
    print(t, ":", len(proj), "project constants in its meaning,", len(data), "of them data; theorems of the project in it:", [n for n in proj if decl[n][0] == "thm"])
    print("   definitions (", len(other), "):", " ".join(n[5:] for n in other))
    lib = {x for n in [t] + proj for x in (ty[n] if n == t else deps[n]) if not x.startswith("Chip.")}
    print("   library constants used directly:", len(lib), "; not from the usual arithmetic:", sorted(x for x in lib if x.split(".")[0] in ("Real", "Finset", "BitVec", "Classical", "Set", "Function"))[:60])
