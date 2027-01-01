"""The library's own generate with a temperature on recorded programs: is the token forced?

    python sampled.py MODEL_DIR PROGRAMS.jsonl TEMPERATURE COUNT [--device cuda|cpu] [--tokens N]

The prefix goes through the model, the host writes the machine's states into the cache, and then model.generate(do_sample=True, temperature=T) draws every token
(top-k and top-p off).  All 43 layers and the output head take part.  The drawn tokens are compared with the emulator's."""
import argparse
import json
import os
import sys

import torch
from transformers import DynamicCache

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", d) for d in ("realrun", "runs")]
import run_real as RR  # noqa: E402
import rvhost as R  # noqa: E402
from run_common import CLOSE, emulator, states_of  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("model")
ap.add_argument("programs")
ap.add_argument("temperature", type=float)
ap.add_argument("count", type=int)
ap.add_argument("--device", default="cuda")
ap.add_argument("--tokens", type=int, default=1000)
a = ap.parse_args()
r = RR.Real(a.model, full=True, dev=a.device)
printable = json.load(open(os.path.join(a.model, "chipformer.json")))["printable"]
halt = R.TOK0 + R.T("HALT")
torch.manual_seed(1)
n = wrong = 0
with torch.no_grad():
    for p in list(map(json.loads, open(a.programs)))[: a.count]:
        pre = p.get("prefix", [CLOSE])
        if p.get("after"):
            continue
        cache = DynamicCache(config=r.cfg)
        for t in pre:
            r.model(input_ids=torch.tensor([[t]], device=a.device), cache=cache, use_cache=True)
        r.inject(cache, [states_of(p)])
        m = min(a.tokens, p["max_tokens"])
        out = r.model.generate(input_ids=torch.tensor([pre + [R.TOK0 + R.T("GO")]], device=a.device), cache=cache, do_sample=True, temperature=a.temperature, top_k=0, top_p=1.0,
                               max_new_tokens=m, eos_token_id=halt, pad_token_id=halt)[0].tolist()[len(pre):]
        want = [x[1] if isinstance(x, tuple) else R.TOK0 + x for x in emulator(p, printable).run(len(out) + 40)][: len(out)]
        k = next((i for i, (u, v) in enumerate(zip(out, want)) if u != v), None)
        n += len(out) - 1 if k is None else k
        wrong += k is not None
        print(p["name"], len(out), "tokens", "equal" if k is None else f"first other token {k}: {out[k]} instead of {want[k]}", flush=True)
print(f"temperature {a.temperature}: {n} drawn tokens right, programs that go wrong: {wrong}")
