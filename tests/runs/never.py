"""Names of the units that were never open.   python never.py UNITS.tsv COVERAGE.npz [COVERAGE.npz ...]"""
import collections
import re
import sys

import numpy as np

rows = [x.rstrip("\n").split("\t") for x in open(sys.argv[1])][1:]
o = sum(np.load(f)["n_open"] for f in sys.argv[2:])
z = np.load(sys.argv[2])
un = z["unit"] & (o == 0)
print("never open:", int(un.sum()), "of", int(z["unit"].sum()))
g = collections.OrderedDict()
for L, u, nm, co, a, b in rows:
    if un[int(L), int(u)]:
        key = re.sub(r"\d+", "#", nm)
        g.setdefault((int(L), key), []).append((nm, co, a, b))
for (L, k), v in sorted(g.items(), key=lambda t: (t[0][0], -len(t[1]))):
    print(L, k, len(v), "|", v[0][0], "| a:", v[0][2][:60], "| b:", v[0][3][:150])
live = z["vh_live"]
nr, nw = sum(np.load(f)["n_read"] for f in sys.argv[2:]), sum(np.load(f)["n_write"] for f in sys.argv[2:])
print("live value heads never read with content:", np.argwhere(live & (nr == 0)).tolist())
print("live value heads never written:", np.argwhere(live & (nw == 0)).tolist())
