"""One table over several compared runs.   python summary.py UNITS.tsv HEADNAMES.tsv OUT_DIR RUN_DIR [RUN_DIR ...]

Reads compare.total.json, compare.jsonl and compare.coverage.npz of every run; writes OUT_DIR/SUMMARY.json, UNITS_OPEN.tsv (every unit: name, at
how many positions it was open), HEADS_USED.tsv (every value head: writes, reads, columns that gave a non-zero number, rows asked, rows written)."""
import json
import os
import sys

import numpy as np

units, headnames, out = sys.argv[1:4]
runs = sys.argv[4:]
SUM = ("programs", "positions", "compared", "differences", "token_differences", "head_differences", "win_differences", "trace_differences", "errors",
       "minus_zero", "steps", "owned")
tot, cov, counts, rng, per = {k: 0 for k in SUM}, {}, {}, {}, []
traces, kinds = [], {}
for r in runs:
    t = json.load(open(os.path.join(r, "compare.total.json")))
    per.append({"run": os.path.basename(r.rstrip("/")), **{k: t[k] for k in SUM}})
    for k in SUM:
        tot[k] += t[k]
    for k, v in t["counts"].items():
        counts[k] = counts.get(k, 0) + v
    for k, v in t["range"].items():
        a = np.array(v)
        rng[k] = a if k not in rng else (np.minimum if k == "min_open" else np.maximum)(rng[k], a)
    z = np.load(os.path.join(r, "compare.coverage.npz"))
    for k in z.files:
        cov[k] = z[k] if k in ("unit", "vh_live") else cov.get(k, 0) + z[k]
    for x in open(os.path.join(r, "compare.jsonl")):
        x = json.loads(x)
        kind = "".join(c for c in x["name"] if not c.isdigit()).split("_")[0]
        e = kinds.setdefault(kind, [0, 0])
        e[0] += 1
        e[1] += x["positions"]
        if x.get("trace") != "equal":
            traces.append((x["name"], x.get("trace"), x.get("edge")))
u, o = cov["unit"], cov["n_open"]
live = cov["vh_live"]
os.makedirs(out, exist_ok=True)
with open(os.path.join(out, "UNITS_OPEN.tsv"), "w") as f:
    f.write("layer\tunit\tname\topen_at_positions\tgate_rounded_at_positions\n")
    for x in open(units).read().split("\n")[1:]:
        if x:
            L, i, nm = x.split("\t")[:3]
            f.write(f"{L}\t{i}\t{nm}\t{int(o[int(L), int(i)])}\t{int(cov['n_rounded'][int(L), int(i)])}\n")
name = {}
for x in open(headnames).read().split("\n")[1:]:
    if x:
        L, j, nm, n = x.split("\t")
        name[int(L), int(j)] = nm
with open(os.path.join(out, "HEADS_USED.tsv"), "w") as f:
    f.write("layer\tkey_head\tvalue_head\tname\twrites\treads_with_content\treads_of_empty_rows\thalvings\tclearings\tcolumns_non_zero\trows_asked\trows_written\n")
    for L, g in np.argwhere(live):
        j = g // 2
        f.write(f"{L}\t{j}\t{g}\t{name[L, j]}\t{cov['n_write'][L, g]}\t{cov['n_read'][L, g]}\t{cov['n_empty'][L, g]}\t{cov['n_half'][L, g]}\t{cov['n_clear'][L, g]}\t"
                f"{int((cov['n_col'][L, g] > 0).sum())}\t{int((cov['n_q'][L, j] > 0).sum())}\t{int((cov['n_k'][L, j] > 0).sum())}\n")
s = {"runs": per, "sum": tot, "programs_by_kind": {k: {"programs": a, "positions": b} for k, (a, b) in sorted(kinds.items())},
     "units": {"live": int(u.sum()), "open_at_least_once": int((u & (o > 0)).sum()), "never_open": int((u & (o == 0)).sum()),
               "by_layer": [[int(u[L].sum()), int((u[L] & (o[L] > 0)).sum())] for L in range(len(u))]},
     "value_heads": {"live": int(live.sum()), "read_with_content": int((live & (cov["n_read"] > 0)).sum()), "written": int((live & (cov["n_write"] > 0)).sum()),
                     "never_written": sorted({name[L, g // 2].rstrip("0123456789") for L, g in np.argwhere(live & (cov["n_write"] == 0))})},
     "gates_rounded": {"positions_times_units": int(cov["n_rounded"].sum()), "units": int((cov["n_rounded"] > 0).sum()),
                       "columns_with_cancelling_roundings_by_layer": [int((cov["n_bent"][L] > 0).sum()) for L in range(len(u))]},
     "closed_gates_with_inexact_sums_by_layer": cov["n_wide"].sum(1).tolist(),
     "ranges": {k: v.tolist() for k, v in rng.items()}, "instructions": dict(sorted(counts.items())),
     "traces_that_differ_from_the_emulator": traces}
json.dump(s, open(os.path.join(out, "SUMMARY.json"), "w"), indent=1)
print(json.dumps({k: s[k] for k in ("sum", "units", "value_heads", "gates_rounded")}, indent=1))
print("traces that differ from the emulator:", len(traces), traces[:12])
