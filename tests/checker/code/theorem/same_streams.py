"""Are the kept streams of part (a) what the published layers give?  A random choice of its programs once more on the published model with my own harness, one token at a time, greedy: tokens and all
1,408 machine columns behind each of the 11 layers, bit for bit.   usage: python3 same_streams.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR SEED NAME:COUNT..."""
import json, random, sys
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from real11 import Real, TOK0
import emu
import run_common as RC
R = random.Random(int(sys.argv[4]))
r = Real(sys.argv[1])
tot = bad = pos = tokbad = 0
names = []
for a in sys.argv[5:]:
    d, k = a.split(":")
    ps = [json.loads(x) for x in open(d + ".jsonl")]
    ps = [p for p in ps if len(np.load(f"{d}/{p['name']}.npz")["ids"]) < 700]
    for p in R.sample(ps, int(k)):
        ids = np.load(f"{d}/{p['name']}.npz")["ids"].astype(np.int64)
        kept = np.load(f"{d}/{p['name']}.resid.npy")
        pre = len(p.get("prefix", [RC.CLOSE]))
        forced = pre + len(p.get("after", []))
        ca = r.cache()
        got = np.zeros_like(kept)
        nxt = None
        for t in range(len(ids)):
            x = int(ids[t]) if t < forced else nxt
            tokbad += x != int(ids[t])
            if t == pre:
                s = RC.states_of(p)
                r.write(ca, 0, [s[L] if s.get(L) is not None else np.zeros((32, 128, 128), dtype=np.float32) for L in range(11)] if isinstance(s, dict) else s)
            row = {}
            nxt = int(r.step(torch.tensor([x]), ca, lambda l, h: row.__setitem__(l, h[0, 0, 2560:].view(torch.int16).cpu().numpy().view(np.uint16)))[0])
            for l in range(11):
                got[t, l] = row[l]
        d_ = (got != kept) & ~(((got & 0x7FFF) == 0) & ((kept & 0x7FFF) == 0))
        tot += got.size
        bad += int(d_.sum())
        pos += len(ids)
        names.append(p["name"])
print("programs", len(names), names)
print("positions", pos, "numbers", tot, "different", bad, "tokens different", tokbad)
