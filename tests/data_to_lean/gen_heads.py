"""Write the stored attention weights as Lean data.  usage: gen_heads.py raw_heads.json OUT_DIR [HEADS_PER_MODULE]"""
import json
import sys

rawf, out = sys.argv[1:3]
PER_MOD = int(sys.argv[3]) if len(sys.argv) > 3 else 2
raw = json.load(open(rawf))
PER_LIT = 16


def lit(x, name, doc):
    h = f"{x:x}"
    if len(h) <= 1024:
        return f"/-- {doc} -/\ndef {name} : ℕ := 0x{h}\n"
    parts = []
    while h:
        parts.append(h[-1024:])
        h = h[:-1024]
    s = f"/-- {doc} -/\ndef {name} : ℕ :=\n"
    s += " +\n".join(f"  0x{p.lstrip('0') or '0'}" + (f" * 2 ^ {4096 * i}" if i else "") for i, p in enumerate(parts))
    return s + "\n"


summary = {}
for layer, heads in raw.items():
    lv = 2 * int(layer) + 1
    if not heads:
        continue
    mods = [heads[i:i + PER_MOD] for i in range(0, len(heads), PER_MOD)]
    for mi, hs in enumerate(mods):
        with open(f"{out}/H{lv}_{mi}.lean", "w") as f:
            f.write(f"/-\nChip.Data.H{lv}_{mi}: stored rows of key heads {mi * PER_MOD} to {mi * PER_MOD + len(hs) - 1} of attention part {lv} (generated from the model file).\n-/\n"
                    "import Chip.HeadData\n\nnamespace Chip.Data\n\n")
            for k, h in enumerate(hs):
                j = mi * PER_MOD + k
                groups = [h[i:i + PER_LIT] for i in range(0, len(h), PER_LIT)]
                for g, rows in enumerate(groups):
                    x, n = 0, 0
                    for tag, i, taps, es in rows:
                        for w in [tag, i] + (taps or [0, 0, 0, 0]) + [len(es)] + [y for e in es for y in e]:
                            x |= w << (16 * n)
                            n += 1
                    f.write(lit(x, f"h{lv}_{j}_{g}", f"{len(rows)} rows"))
                f.write(f"/-- the stored rows of key head {j} -/\ndef H{lv}h{j} : List (ℕ × ℕ) := [" + ", ".join(f"({len(rows)}, h{lv}_{j}_{g})" for g, rows in enumerate(groups)) + "]\n\n")
            f.write("end Chip.Data\n")
    summary[lv] = (len(heads), len(mods))
with open(f"{out}/HAll.lean", "w") as f:
    f.write("/-\nChip.Data.HAll: the stored rows of the key heads of each attention part (generated).\n-/\n")
    for lv, (n, m) in summary.items():
        for i in range(m):
            f.write(f"import Chip.Data.H{lv}_{i}\n")
    f.write("\nnamespace Chip.Data\n")
    for lv, (n, m) in summary.items():
        f.write(f"\n/-- the {n} key heads of attention part {lv} -/\ndef hlits{lv} : List (List (ℕ × ℕ)) := [" + ", ".join(f"H{lv}h{j}" for j in range(n)) + "]\n")
    f.write("\nend Chip.Data\n")
print(summary)
