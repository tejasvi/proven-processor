"""The counter rows that the repaired `HoldsRun` speaks of (`KeptC`), on the kept states of the published model behind records: heads 1 to 3 of part 1 and head 0 of part 3.
usage: python3 -I holdsrun.py FILE..."""
import sys
from fractions import Fraction as Q
tot = bad = 0
for f in sys.argv[1:]:
    st, n = {}, None
    for line in open(f):
        w = line.split()
        if w[0] == "P":
            n = int(w[3])
        elif w[0] == "Z":
            l, j, x, r, c, m, e = map(int, w[1:])
            if (l == 1 and j in (1, 2, 3)) or (l == 3 and j == 0):
                st[l, j, x, r, c] = Q(m) * Q(2) ** e
    out = []
    for l, j in ((1, 1), (1, 2), (1, 3), (3, 0)):
        r0 = {c: v for (a, b, x, r, c), v in st.items() if (a, b, x, r) == (l, j, 0, 0)}
        r1 = {c: v for (a, b, x, r, c), v in st.items() if (a, b, x, r) == (l, j, 0, 1)}
        oth = [k for k in st if k[:3] == (l, j, 0) and k[3] > 1]
        ok1 = r1 in ({}, {0: Q(2) ** 24, 1: Q(2) ** 24})
        if r0:
            ms = [m for m in range(81) if set(r0) == {2} and abs(r0[2] - 128 / Q(2) ** m) <= Q(m, 2 ** 19) * 128 / Q(2) ** m]
            ok0, m = bool(ms), (ms or [None])[0]
            exact = ok0 and r0[2] == 128 / Q(2) ** m
        else:
            ok0, m, exact = True, "empty", True
        ok = ok0 and ok1 and not oth and (j != 1 or l != 1 or m == n)
        tot += 1; bad += not ok
        out.append(f"{l}.{j}: {m}{'' if exact else ' (not exact)'}{'' if ok else ' WRONG'}")
    print(f.split("/")[-2] + "/" + f.split("/")[-1], "instructions since the jump", n, "; counters", ", ".join(out))
print("counters looked at", tot, "wrong", bad)
