"""The tables of CHAT_TEST.md from the files that chat_test.py wrote.

    python chat_table.py DIR        DIR holds default_00.json ... and slow_00.json ..."""
import glob
import json
import os
import sys

D = sys.argv[1]
way = {}
for f in sorted(glob.glob(os.path.join(D, "default_*.json")) + glob.glob(os.path.join(D, "slow_*.json"))):
    r = json.load(open(f))
    way.setdefault(r["way"], []).append(r)
KEYS = ("positions", "prompt tokens", "machine tokens", "text tokens", "calls", "numbers compared", "numbers that differ", "code columns speak", "next token differs", "language model speaks", "of these no token of the language model",
        "results below 2^-126", "numbers compared behind all layers")
LAYERS = "differences behind single layers: how many, first position, interpreter, chat program"
for w, rs in way.items():
    print(f"\n{w}: {len(rs)} conversations, {sum(r['calls'] > 0 for r in rs)} with a call, {sum(r['calls'] > 1 for r in rs)} with more than one")
    for kind in ("short", "two calls", "long text", "other signs", None):
        q = [r for r in rs if kind in (None, r["kind"])]
        print(f"  {kind or 'all':12s}", len(q), {k: f"{sum(r.get(k) or 0 for r in q):,}" for k in KEYS})
    print("  interpreter stopped:", [(r["number"], r["interpreter stopped"]) for r in rs if "interpreter stopped" in r])
    print("  stopped by an error:", [(r["number"], r["stopped by an error"]) for r in rs if r["stopped by an error"]])
    print("  first differences:", [(r["number"], r["first difference"]) for r in rs if "first difference" in r], [(r["number"], r["first other token"]) for r in rs if "first other token" in r])
    print("  different from the author's reference machine:", [(r["number"], r["difference from the author's reference machine"]) for r in rs if r["difference from the author's reference machine"]])
    print("  other winner of the output head:", sum(r["other winner of the output head"] or 0 for r in rs), " code columns speak behind the prompt:", [r["number"] for r in rs if r.get("code columns speak behind the prompt")], "asked for", sum("code columns speak behind the prompt" in r for r in rs))
    print("  small numbers:", [(r["number"], r["results below 2^-126"], r.get("columns with such results")) for r in rs if r.get("results below 2^-126")])
    print("  behind single layers:", {(r["number"], k): v for r in rs for k, v in r.get(LAYERS, {}).items()})
    print("  longest answers:", sorted(((r.get("positions") or 0, r["number"]) for r in rs), reverse=True)[:4])
both = [(a, b) for a in way.get("default", []) for b in way.get("slow", []) if a["number"] == b["number"]]
n = [min(len(a["tokens"]), len(b["tokens"])) for a, b in both]
print("\nboth ways:", len(both), "conversations; the same tokens as far as both go:", sum(a["tokens"][:k] == b["tokens"][:k] for (a, b), k in zip(both, n)), "; the same to the end:", sum(a["tokens"] == b["tokens"] for a, b in both),
      "; first different token:", [(a["number"], next(i for i in range(k) if a["tokens"][i] != b["tokens"][i])) for (a, b), k in zip(both, n) if a["tokens"][:k] != b["tokens"][:k]])
