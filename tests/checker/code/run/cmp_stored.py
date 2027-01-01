"""usage: python3 cmp_stored.py PREFIX.pkl LEAN_OUT.txt      M.step's records against the tokens that the published model said"""
import pickle, sys
from collections import Counter
sys.path.insert(0, sys.path[0])
import emu
meta = pickle.load(open(sys.argv[1], "rb"))
tot, bad, recs, fam, ends, shown = 0, 0, 0, Counter(), Counter(), 0
wrapped = 0
for line in open(sys.argv[2]):
    if not line.startswith("T "):
        continue
    f = line.rstrip("\n").split(" ")
    m = meta[f[1]]
    parts, cur = [], None
    for x in f[3:]:
        if x == "/":
            cur = []
            parts.append(cur)
        elif x == "|":
            parts.append(None)
            cur = None
        elif x:
            cur.append(int(x))
    pos, wrong = 1, None
    for k, r in enumerate(parts):
        if r is None:
            pos += m["skip"][k]
            continue
        want = m["toks"][pos:pos + len(r)]
        c = min(len(want), len(r))
        if want != r[:c]:
            wrong = (k, pos, want, r)
            break
        pos += len(r)
        tot += c
        recs += 1
        for t in r[:c]:
            fam[emu.tname(t).split("(")[0]] += 1
    left = len(m["toks"]) - pos
    ends[(m["end"], f[2], "all tokens used" if left <= 0 else "tokens left")] += 1
    if wrong:
        bad += 1
        if shown < 6:
            shown += 1
            print("DIFFERENT", f[1], "record", wrong[0], "token", wrong[1], "model", [emu.tname(x) for x in wrong[2]], "M.step", [emu.tname(x) for x in wrong[3]], m["end"])
print("programs", len(meta), "with a difference", bad, "; records of base instructions", recs, "tokens compared", tot)
print("token families", dict(fam))
print("ends (stored run, M.step, rest):", dict(ends))
