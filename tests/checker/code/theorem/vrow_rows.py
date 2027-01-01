"""A sample of vocabulary rows as raw patterns for the Lean test of `vrow`.   usage: python3 -I vrow_rows.py MODEL_DIR LEAN_TABLES OUT.txt"""
import json, os, random, struct, sys
import numpy as np
model, tables, out = sys.argv[1:4]
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            h = json.loads(f.read(n)).get("model.embed_tokens.weight")
        if h:
            E = np.memmap(p, dtype="<u2", mode="r", offset=8 + n + h["data_offsets"][0], shape=tuple(h["shape"]))
            break
slot = {}
for line in open(tables):
    f = line.split("\t")
    if f[0] == "v":
        slot[int(f[1])] = int(f[2])
r = random.Random(2)
rows = [*range(0, 300), *range(248040, 248330), *range(478600, 478656), *(r.randrange(478656) for _ in range(2500)), *(248320 + b + d for b in (0, 32768, 65536, 98304, 98308, 163844, 229380, 229892, 229900, 229916, 229932, 230060, 230316) for d in (-1, 0, 1, 2, 3) if 0 <= b + d < 230324)]
with open(out, "w") as f:
    for q in sorted(set(rows)):
        row = np.array(E[q, 2560:])
        t = sum(int(row[slot[158 + i]] != 0) << i for i in range(128)) if q < 248320 else 0
        f.write(f"{q} {t} " + " ".join(f"{s}:{int(row[s])}" for s in np.nonzero(row)[0]) + "\n")
print("rows", len(set(rows)))
