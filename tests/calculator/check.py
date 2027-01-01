"""check.py CASES.json ORIGINAL PLAIN [PLAIN_CHAIN]: compares what the two calculators printed (results of emu) with each other and with Python, and counts tokens"""
import collections
import json
import sys

info = json.load(open(sys.argv[1]))


def load(p):
    r = {}
    for l in open(p):
        i, o, ins, own, tok, printed, low, fault = l.rstrip("\n").split("\t")
        r[int(i)] = {"out": [int(o[k:k + 4], 16) for k in range(0, len(o), 4)], "ins": int(ins), "own": int(own), "tok": int(tok), "printed": int(printed), "low": int(low, 16), "fault": fault}
    return r


def answer(o):
    """the line between the two marks of a tool response, if the rest is as it must be"""
    head, tail = [10, 256, 10], [257, 10, 258, 10, 10, 259, 10]
    if o[:3] != head or o[-7:] != tail or any(c > 255 for c in o[3:-7]):
        return None
    return bytes(o[3:-7]).decode("latin-1")


rs = [load(p) for p in sys.argv[2:]]
names = ["original", "plain", "plain, one conversation"][:len(rs)]
print(len(info), "calls;", ", ".join(f"{n}: {len(r)} results, faults {sum(x['fault'] != '-' for x in r.values())}, lowest stack pointer {min(x['low'] for x in r.values()):#x}" for n, r in zip(names, rs)))
for n, r in zip(names[1:], rs[1:]):
    d = [i for i in range(len(info)) if r[i]["out"] != rs[0][i]["out"]]
    print(f"{n}: other output than the original in {len(d)} calls", [(info[i]["text"], answer(rs[0][i]["out"]), answer(r[i]["out"])) for i in d[:5]])
bad, no, limit = collections.Counter(), [], collections.Counter()
for i, c in enumerate(info):
    a = answer(rs[1][i]["out"])
    assert a is not None, c
    if a.startswith("error (too"):
        limit[c["kind"], a.strip()] += 1
    elif a != c["python"]:
        bad[c["kind"]] += 1
        no.append((c["kind"], c["text"][:60], a.strip()[:70], (c["python"] or "None").strip()[:70]))
print("limits named by the program:", dict(limit))
print("other answer than Python:", dict(bad))
for x in no[:60]:
    print("   ", x)
kinds = collections.defaultdict(list)
for i, c in enumerate(info):
    kinds[c["kind"]].append(i)
print(f"{'kind':16s} {'calls':>6s} | tokens of the original: median, largest | plain: median, largest | plain / original | instructions plain: median, largest")
med = lambda v: sorted(v)[len(v) // 2]
for k, v in kinds.items():
    a, b = [rs[0][i]["tok"] for i in v], [rs[1][i]["tok"] for i in v]
    q = [y / x for x, y in zip(a, b)]
    n = [rs[1][i]["ins"] for i in v]
    print(f"{k:16s} {len(v):6d} | {med(a):6d} {max(a):6d} | {med(b):6d} {max(b):7d} | {med(q):5.2f} {max(q):5.2f} | {med(n)} {max(n)} | {info[max(v, key=lambda i: rs[1][i]['tok'])]['text'][:70]}")
over = [i for i in range(len(info)) if rs[1][i]["tok"] > 60000]
print("more than 60,000 tokens in one call: plain", len(over), "original", sum(r["tok"] > 60000 for r in rs[0].values()))
for i in sorted(over, key=lambda i: -rs[1][i]["tok"])[:12]:
    print("   ", rs[1][i]["tok"], rs[0][i]["tok"], info[i]["kind"], info[i]["text"][:90])
