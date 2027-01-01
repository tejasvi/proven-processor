"""The tables of RULES.md from the result files of rules.py:   python table.py RESULTS_DIR > TABLES.md"""
import glob
import json
import os
import re
import sys

RULES = [("rounding to 16 bits", ("rb", "rb_short", "rb_near", "rb_mono")), ("activation and gate", ("silu", "sigm", "silu, sigm")), ("sum", ("RowRule",)),
         ("norm", ("NormRule", "NormRuleG")), ("write to the state", ("StateRule",)), ("read from the state", ("ReadRule",)), ("choice of the token", ("sampler", "draw"))]
NAMES = {"l4": "NVIDIA L4", "a100": "NVIDIA A100", "t4": "NVIDIA T4", "sapphire_rapids": "Intel Sapphire Rapids (AMX)", "cascade_lake": "Intel Cascade Lake (AVX-512)",
         "haswell": "Intel Haswell (AVX2)", "epyc_genoa": "AMD EPYC Genoa (AVX-512, 16-bit dot products)", "neoverse_n1": "ARM Neoverse-N1", "neoverse_v2": "ARM Neoverse-V2 (16-bit instructions)"}
ORDER = list(NAMES)


def rule_of(r):
    for name, keys in RULES:
        if any(r == k or (k == "sampler" and r.startswith("sampler")) for k in keys):
            return name
    return r


runs = {}
for f in sorted(glob.glob(os.path.join(sys.argv[1], "*.json"))):
    tag = os.path.basename(f)[:-5]
    d = json.load(open(f))
    c = {}
    for t in d["tests"]:
        k = rule_of(t["rule"])
        a = c.setdefault(k, [0, 0, 0, 0.0])
        a[0] += 1
        a[1] += t["cases"]
        a[2] += t["failures"]
        a[3] = max(a[3], t["largest_share_of_allowed_error"] or 0)
    runs[tag] = (d["machine"], c, d["tests"])
runs = dict(sorted(runs.items(), key=lambda kv: (ORDER.index(kv[0].split(".")[0]), kv[0])))

print("## Cases by rule\n")
print("| run | " + " | ".join(n for n, _ in RULES) + " | all cases | failures |")
print("|---|" + "---|" * (len(RULES) + 2))
for tag, (m, c, _) in runs.items():
    if "more_tokens" in tag:
        continue
    cell = lambda n: "not run" if n not in c else f"{c[n][1]:,}" + (f" (**{c[n][2]:,} wrong**)" if c[n][2] else "")      # noqa: E731
    print(f"| {tag} | " + " | ".join(cell(n) for n, _ in RULES) + f" | {sum(v[1] for v in c.values()):,} | {sum(v[2] for v in c.values()):,} |")
print("\n## Largest share of the allowed error that was used\n")
print("| run | " + " | ".join(n for n, _ in RULES) + " |")
print("|---|" + "---|" * len(RULES))
for tag, (m, c, _) in runs.items():
    if "more_tokens" not in tag:
        print(f"| {tag} | " + " | ".join("" if n not in c else f"{c[n][3]:.2g}" for n, _ in RULES) + " |")
print("\n## Rows of the rule for sums\n")
print("| run | rows whose sum is exact by the rule | of these wrong | other rows with products | outside the bound |")
print("|---|---|---|---|---|")
for tag, (m, c, tests) in runs.items():
    if "more_tokens" not in tag:
        g = [re.search(r"exact-sum rows (\d+) \(wrong (\d+)\), other rows (\d+) \(outside the bound (\d+)\)", t["note"]) for t in tests if t["rule"] == "RowRule"]
        n = [sum(int(x.group(i)) for x in g if x) for i in range(1, 5)]
        print(f"| {tag} | " + " | ".join(f"{x:,}" for x in n) + " |")
print("\n## Several tokens or programs in one call (outside the claim)\n")
print("| run | calls tested | calls with wrong rows | which |")
print("|---|---|---|---|")
for tag, (m, c, tests) in runs.items():
    if "more_tokens" in tag:
        bad = [t["test"].replace(" in one call (outside the claim)", "") + f": {t['failures']:,} of {t['cases']:,}" for t in tests if t["failures"]]
        print(f"| {tag} | {len(tests)} | {len(bad)} | {'; '.join(bad[:6]) + (' ...' if len(bad) > 6 else '')} |")
print("\n## Machines\n")
print("| run | processor | software |")
print("|---|---|---|")
for tag, (m, c, _) in runs.items():
    gpu = m.get("gpu")
    sw = f"torch {m['torch']}, transformers {m['transformers']}" + (f", CUDA {m['cuda']}, driver {m['driver']}" if gpu else f", {m['cpu_capability']}, {m['threads']} threads, oneDNN {'on' if m.get('onednn') else 'off'}") + \
        (f", flash-linear-attention {m['fla']}" if m.get("fla") else "") + (", 16-bit reduction allowed (torch's default)" if gpu and m.get("allow_bf16_reduced_precision_reduction") else "")
    print(f"| {tag} | {gpu or m['cpu']} | {sw} |")
print("\nprograms: " + "; ".join(sorted({json.dumps(m.get("programs_sha256")) for m, _, _ in runs.values()})))
