"""Write the module that joins the stored units of each part.  usage: gen_all.py DATA_DIR"""
import json
import sys

d = sys.argv[1]
s = json.load(open(f"{d}/summary.json"))["summary"]
with open(f"{d}/All.lean", "w") as f:
    f.write("/-\nChip.Data.All: the stored units of each feed-forward part, in file order (generated).\n-/\nimport Chip.Decode\nimport Chip.Data.Tables\n")
    for lv, (n, m) in s.items():
        for i in range(m):
            f.write(f"import Chip.Data.R{lv}_{i}\n")
    f.write("\nnamespace Chip.Data\n")
    for lv, (n, m) in s.items():
        if m:
            f.write(f"\n/-- the {n} stored units of feed-forward part {lv} -/\ndef lits{lv} : List (ℕ × ℕ) := " + " ++ ".join(f"R{lv}_{i}" for i in range(m)) + "\n")
    f.write("\nend Chip.Data\n")
