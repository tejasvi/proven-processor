#!/usr/bin/env python3
"""sample_run.py REALRUN_DIR MODEL_DIR PROGRAMS.jsonl OUT_DIR NAME [TEMPERATURE] [SEED]   one program on the published model, every next token drawn at random from the whole vocabulary.
The scores of the output head are divided by the temperature, made into probabilities (softmax in 32 bits) and one token is drawn.  Kept: the tokens, and for every step the distance between the two
greatest scores and the probability of the token that was drawn."""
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

model, programs, out_dir, name = sys.argv[2:6]
T = float(sys.argv[6]) if len(sys.argv) > 6 else 1.0
seed = int(sys.argv[7]) if len(sys.argv) > 7 else 0
p = next(q for q in map(json.loads, open(programs)) if q["name"] == name)
r = run_real.Real(model, full=True)
g = torch.Generator(device=r.dev).manual_seed(seed)
cache = DynamicCache(config=r.cfg)
ids, gap, prob = [], [], []


@torch.no_grad()
def step(t):
    out = r.model(input_ids=torch.tensor([[t]], device=r.dev), cache=cache, use_cache=True).logits[0, -1].float()
    q = torch.softmax(out / T, -1)
    n = int(torch.multinomial(q, 1, generator=g))
    top = out.topk(2).values
    return n, float(top[0] - top[1]), float(q[n])


t0 = time.time()
for t in p.get("prefix", [CLOSE]):
    n, _, _ = step(t)
    ids.append(t)
r.inject(cache, [states_of(p)])
first = len(ids)
while len(ids) - first < p["max_tokens"]:
    ids.append(n)
    if n == R.TOK0 + R.T("HALT"):
        break
    n, a, b = step(n)
    gap.append(a)
    prob.append(b)
dt = time.time() - t0
os.makedirs(out_dir, exist_ok=True)
np.savez_compressed(os.path.join(out_dir, name + ".npz"), ids=np.array(ids), gap=np.array(gap, dtype=np.float32), probability=np.array(prob, dtype=np.float32))
json.dump({"program": name, "temperature": T, "seed": seed, "gpu": torch.cuda.get_device_name(0), "torch": torch.__version__, "seconds": round(dt, 1), "tokens": len(ids) - first}, open(os.path.join(out_dir, name + ".json"), "w"), indent=1)
print(f"{name}: temperature {T}, seed {seed}, {len(ids) - first} tokens with the start token in {dt:.0f} s; distance of the two greatest scores at least {min(gap):.0f}; "
      f"smallest probability of a drawn token {min(prob)}", flush=True)
