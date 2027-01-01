"""Choose programs that open units which other runs leave closed.

    python choose.py OUT.jsonl BASE_COVERAGE.npz[,MORE.npz] PROGRAMS.jsonl=COVERAGE.npz [...] 

Greedy: the program that opens most new units per token first, until nothing new is left."""
import json
import sys

import numpy as np

out, base = sys.argv[1:3]
done = sum(np.load(f)["n_open"] for f in base.split(",")) > 0
unit = np.load(base.split(",")[0])["unit"]
progs, bits, sizes = {}, [], []
order = []
for a in sys.argv[3:]:
    p, c = a.split("=")
    z = np.load(c)
    by = {q["name"]: q for q in map(json.loads, open(p))}
    for nm, b, s in zip(z["names"], z["each"], z["sizes"]):
        order.append(by[str(nm)])
        bits.append(np.unpackbits(b)[:unit.size].astype(bool))
        sizes.append(int(s))
bits = np.stack(bits) & (unit & ~done).reshape(-1)
sizes = np.array(sizes)
print("closed before:", int((unit & ~done).sum()), "of", int(unit.sum()), "; open in some candidate:", int(bits.any(0).sum()))
left = bits.copy()
pick = []
while left.any():
    gain = left.sum(1) / (sizes + 30)
    i = int(gain.argmax())
    pick.append(i)
    left &= ~left[i]
with open(out, "w") as f:
    for i in pick:
        f.write(json.dumps(order[i]) + "\n")
print(len(pick), "programs,", int(sizes[pick].sum()), "tokens")
