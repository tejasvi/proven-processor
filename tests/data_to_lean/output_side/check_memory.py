#!/usr/bin/env python3
"""check_memory.py REALRUN_DIR MODEL_DIR PROGRAMS.jsonl [TOKENS]   do the 32 original layers keep their states at the tokens of the machine?
The whole model reads a text, the host writes the machine's states, and the model runs the program, one token at a time.  After every token the states of the 24 recurrent original layers
are compared with those before the start token, number by number, and the values that the 8 full attention layers store for the token are counted when they are not 0.  As a control the same
comparison is made for one more token of text behind the run: there the states must change."""
import json
import sys

import torch

sys.path.insert(0, sys.argv[1])
import run_real
import rvhost as R
from run_common import CLOSE, states_of
from transformers import AutoTokenizer, DynamicCache

TEXT = "The quick brown fox jumps over the lazy dog. Compute 17 * 23 and say which prime numbers divide it.\n"
model, programs = sys.argv[2], sys.argv[3]
limit = int(sys.argv[4]) if len(sys.argv) > 4 else 400
r = run_real.Real(model, full=True)
kinds = r.cfg.layer_types
rec = [L for L in range(run_real.N, len(kinds)) if kinds[L] == "linear_attention"]
att = [L for L in range(run_real.N, len(kinds)) if kinds[L] != "linear_attention"]
print(len(rec), "recurrent and", len(att), "full attention layers behind the machine;", torch.cuda.get_device_name(0), torch.__version__, flush=True)
text = AutoTokenizer.from_pretrained(model)(TEXT)["input_ids"]


@torch.no_grad()
def one(p):
    cache = DynamicCache(config=r.cfg)
    prefix = text + [CLOSE]
    out = None
    for t in prefix:
        out = r.model(input_ids=torch.tensor([[t]], device=r.dev), cache=cache, use_cache=True)
    r.inject(cache, [states_of(p)])
    nxt = int(out.logits[0, -1].argmax())
    states = lambda: [cache.layers[L].recurrent_states[0].clone() for L in rec]
    first = states()
    size = sum(s.numel() for s in first)
    full = sum(int(torch.count_nonzero(s)) for s in first)
    bad = vals = n = 0
    while n < limit:
        n += 1
        last = nxt
        out = r.model(input_ids=torch.tensor([[nxt]], device=r.dev), cache=cache, use_cache=True)
        bad += sum(int((a != b).sum()) for a, b in zip(first, states()))
        vals += sum(int(torch.count_nonzero(cache.layers[L].values[:, :, -1])) for L in att)
        nxt = int(out.logits[0, -1].argmax())
        if last == R.TOK0 + R.T("HALT"):
            break
    out = r.model(input_ids=torch.tensor([[text[0]]], device=r.dev), cache=cache, use_cache=True)
    control = sum(int((a != b).sum()) for a, b in zip(first, states()))
    print(f"{p['name']}: text of {len(prefix)} tokens, {n} tokens of the machine, halted {last == R.TOK0 + R.T('HALT')}; {size:,} numbers in the states, {full:,} not 0; "
          f"different after a machine token, added over all tokens: {bad:,}; stored values not 0: {vals:,}; control, one token of text behind the run: {control:,} different", flush=True)


for x in open(programs):
    one(json.loads(x))
