#!/usr/bin/env python3
"""greedy_run.py REALRUN_DIR MODEL_DIR PROGRAMS.jsonl OUT_DIR   the programs side by side on the published model, all 43 layers; the next token is the one with the greatest score of the whole vocabulary.
Kept: the tokens, and for every step the distance between the two greatest scores."""
import json
import os
import sys
import time

import numpy as np
import torch

sys.path.insert(0, sys.argv[1])
import run_real
import rvhost as R
from run_common import CLOSE, states_of
from transformers import DynamicCache

model, programs, out_dir = sys.argv[2:5]
ps = [json.loads(x) for x in open(programs)]
B, limit = len(ps), max(p["max_tokens"] for p in ps)
r = run_real.Real(model, full=True)
cache = DynamicCache(config=r.cfg)
ids = torch.zeros((limit + 2, B), dtype=torch.long, device=r.dev)
gap = torch.zeros((limit + 2, B), dtype=torch.float32, device=r.dev)
halt = R.TOK0 + R.T("HALT")


@torch.no_grad()
def step(n, x):
    """token x (one of each program) at position n; the next tokens"""
    ids[n] = x
    out = r.model(input_ids=x[:, None], cache=cache, use_cache=True).logits[:, -1].float()
    top = out.topk(2, -1)
    gap[n] = top.values[:, 0] - top.values[:, 1]
    return top.indices[:, 0]


t0 = time.time()
x = step(0, torch.full((B,), CLOSE, device=r.dev))
r.inject(cache, [states_of(p) for p in ps])
end = torch.zeros(B, dtype=torch.bool, device=r.dev)
n = 1
while n <= limit:
    end |= x == halt
    x = step(n, x)
    n += 1
    if n % 64 == 0 and bool(end.all()):
        break
dt = time.time() - t0
os.makedirs(out_dir, exist_ok=True)
I, G = ids[:n].cpu().numpy(), gap[:n].cpu().numpy()
for b, p in enumerate(ps):
    stop = np.nonzero(I[1:, b] == halt)[0]
    m = int(stop[0]) + 2 if len(stop) else n
    np.savez_compressed(os.path.join(out_dir, p["name"] + ".npz"), ids=I[:m, b], gap=G[:m, b])
    print(f"{p['name']}: {m - 1} tokens with the start token, halted {bool(len(stop))}; distance of the two greatest scores behind the start token at least {G[1:m - 1, b].min():.0f}", flush=True)
json.dump({"choice": "greatest score", "programs_side_by_side": B, "gpu": torch.cuda.get_device_name(0), "torch": torch.__version__, "transformers": run_real.transformers.__version__, "seconds": round(dt, 1), "positions": n,
           "allow_bf16_reduced_precision_reduction": torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction}, open(os.path.join(out_dir, "settings.json"), "w"), indent=1)
print(f"{n} positions of {B} programs in {dt:.0f} s", flush=True)
