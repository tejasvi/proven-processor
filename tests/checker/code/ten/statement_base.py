"""What must a reader read?  From the TYPE of a statement, follow types and definitions (never proofs of theorems).  Lists the project's definitions
and the library constants they stand on directly.   usage: python3 -I statement_base.py ten.export"""
import re, sys
src = open(__file__.replace("statement_base.py", "walk.py")).read()
sys.argv = ["walk.py", sys.argv[1]]
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    exec(src)
ty = {n: used(d[1][0]) for n, d in decl.items()}
for t in ("Chip.add_right", "Chip.sra_right", "Chip.slt_right", "Chip.run_exists"):
    seen, st = set(), [t]
    first = True
    while st:
        n = st.pop()
        if n in seen:
            continue
        seen.add(n)
        d = decl[n]
        if d[0] == "thm" or n == t:
            st.extend(ty[n])
        else:
            st.extend(deps[n])
    proj = sorted(n for n in seen if n.startswith("Chip.") and n != t)
    data = [n for n in proj if n.startswith("Chip.Data.")]
    other = [n for n in proj if not n.startswith("Chip.Data.") and not re.search(r"\.(rec|casesOn|recOn|brecOn|below|noConfusion|noConfusionType|_f|match_\d+|mk|go)$|\._|match_", n)]
    print(t, ":", len(proj), "project constants in its meaning,", len(data), "of them data;", "theorems of the project in it:", [n for n in proj if decl[n][0] == "thm"])
    print("   definitions to read:", other)
    lib = set()
    for n in [t] + proj:
        lib |= {x for x in (ty[n] if n == t else deps[n]) if not x.startswith("Chip.")}
    print("   library constants used directly:", sorted(lib))
