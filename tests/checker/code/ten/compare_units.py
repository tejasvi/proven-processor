"""Compare what Lean evaluates (lean_<part>.txt) with what my reader found in the weight file (file_<layer>.txt), unit by unit, with multiplicity.
usage: python3 -I compare_units.py LEAN_DIR FILE_DIR"""
import sys
lean, file = sys.argv[1:3]


def rd(path):
    d = {}
    for line in open(path):
        u, dn, up, ga = line.rstrip("\n").split("\t")
        assert int(u) not in d
        d[int(u)] = tuple(tuple(sorted(tuple(map(int, e.split(":"))) for e in x.split())) for x in (dn, up, ga))
    return d


tot = 0
for L in range(11):
    a, b = rd(f"{lean}/lean_{2 * L + 2}.txt"), rd(f"{file}/file_{L}.txt")
    dup = sum(1 for v in a.values() for x in v if len({c for c, _ in x}) != len(x))
    zero = sum(1 for v in a.values() for x in v for _, p in x if p in (0, 0x8000))
    n = [sum(len(v[k]) for v in b.values()) for k in range(3)]
    m = [sum(len(v[k]) for v in a.values()) for k in range(3)]
    low = min((c for v in a.values() for x in v for c, _ in x), default=None)
    high = max((c for v in a.values() for x in v for c, _ in x), default=None)
    diff = [u for u in sorted(set(a) | set(b)) if a.get(u) != b.get(u)]
    print(f"layer {L} (part {2 * L + 2}): units in Lean {len(a)}, in the file {len(b)}; numbers down/up/gate in Lean {m}, in the file {n}; "
          f"columns {low}..{high}; rows with a column twice {dup}; stored zeros {zero}; units that differ {len(diff)} {diff[:5]}")
    tot += len(diff)
print("units that differ in all layers:", tot)
