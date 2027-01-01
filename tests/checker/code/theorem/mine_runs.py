"""My own programs with the tokens that the published model said for them, in the format that net64.py reads (without residual streams).   usage: python3 mine_runs.py RUN_CODE_DIR OUT_DIR"""
import json, os, pickle, sys
import numpy as np
d, out = sys.argv[1:3]
os.makedirs(out, exist_ok=True)
f = open(out + ".jsonl", "w")
n = t = 0
runs = lambda m: {str(i): [int(m[i])] for i in m if m[i]}
for g in ("g1", "g2", "g3"):
    progs = pickle.load(open(f"{d}/{g}_progs.pkl", "rb"))
    res = {r["name"]: r for r in pickle.load(open(f"{d}/{g}_model.pkl", "rb"))["res"]}
    for p in progs:
        r = res[p["name"]]
        ids = np.array([248059] + [248320 + x for x in [r["go"]] + r["toks"]], dtype=np.int64)
        name = f"{g}_{p['name']}"
        np.savez(f"{out}/{name}.npz", ids=ids)
        f.write(json.dumps(dict(name=name, pc=0x40000 + 4 * p["start"], regs=[int(x) for x in p["regs"]], rom=runs(p["raw"]), ram=runs(p["ram"]), drom=runs(p["drom"]), n=int(p["n0"]), mytext=runs(p["text"]),
                                max_tokens=0)) + "\n")
        n += 1
        t += len(ids) - 1
print("programs", n, "tokens", t)
