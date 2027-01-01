"""Which units were open in my evaluation, against the two lists of part (a).   usage: python3 -I open_sets.py UNITS_OPEN.tsv NEVER_OPEN.tsv NPZ..."""
import sys
import numpy as np
opened = {tuple(map(int, l.split("\t")[:2])): int(l.split("\t")[3]) for l in open(sys.argv[1]).read().splitlines()[1:]}
never = {tuple(map(int, l.split("\t")[:2])) for l in open(sys.argv[2]).read().splitlines()[1:]}
print("their lists: units with a line", len(opened), "of them open at some position", sum(v > 0 for v in opened.values()), "; never open", len(never), "; in both", len({k for k, v in opened.items() if v > 0} & never))
U = None
for f in sys.argv[3:]:
    z = np.load(f)
    o = z["opened"]
    s = {(int(a), int(b)) for a, b in zip(*np.nonzero(o))}
    U = s if U is None else U | s
    print(f, "positions", int(z["npos"]), "units open", len(s), "; of them on the list `never open`:", len(s & never), sorted(s & never)[:5], "; not open in part (a)'s runs:", len(s - {k for k, v in opened.items() if v > 0}))
print("all together", len(U), "; equal to part (a)'s open units:", U == {k for k, v in opened.items() if v > 0}, "; missing", len({k for k, v in opened.items() if v > 0} - U), "extra", len(U - {k for k, v in opened.items() if v > 0}))
