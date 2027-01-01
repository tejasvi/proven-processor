"""Which columns do the six feed-forward parts read, and which of them does the theorem leave free?   usage: python3 -I what_is_read.py LEAN_DIR FILE_DIR"""
import sys
lean, file = sys.argv[1:3]
own, slot, level, old = {}, {}, {}, {}
for line in open(f"{lean}/tables.txt"):
    f = line.split("\t")
    if f[0] == "v":
        slot[int(f[1])], old[int(f[1])], level[int(f[1])] = int(f[2]), int(f[3]), int(f[4])
    else:
        own[int(f[1]), int(f[2])] = int(f[3])
early = set([1] + [*range(120, 132)] + [*range(368, 434)] + [*range(521, 537)] + [*range(566, 650)] + [*range(761, 896)])
reads = set([*range(2689, 2721)] + [*range(2721, 2725)] + [*range(2757, 2789)])
total = 0
gate_early, free_gate, free_up = set(), {}, {}
for l in range(10, 21, 2):
    for line in open(f"{file}/file_{l // 2 - 1}.txt"):
        i, d, u, g = line.rstrip("\n").split("\t")
        total += len(d.split()) + len(u.split()) + len(g.split())
        o = int(d.split(":")[0]) - 2560
        for kind, row in (("up", u), ("gate", g)):
            for z in row.split():
                s = int(z.split(":")[0]) - 2560
                if s < 62:
                    continue
                v = own[l, s]
                if v in early:
                    gate_early.add(v)
                elif level[v] <= 10 or (level[v] % 2 == 0 and v not in reads):       # born before part 10, or written by an attention part in between
                    (free_gate if kind == "gate" else free_up).setdefault(v, set()).add((l, s == o))
print("non-zero numbers in the six feed-forward parts:", total)
print("values of `early` that are read:", len(gate_early), "of", len(early), "; not read:", sorted(early - gate_early)[:20])
print("free values that stand in a gate row:", len(free_gate), sorted((min(free_gate), max(free_gate))) if free_gate else "")
print("free values that stand in an up row:", len(free_up), "; of them only in the unit that takes the value out of its own column:", sum(all(own_col for _, own_col in w) for w in free_up.values()))
only = {v: sorted({l for l, _ in w}) for v, w in free_gate.items()}
print("   the gate ones:", dict(list(sorted(only.items()))[:70]))
