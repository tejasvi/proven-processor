"""Keeps what real runs feed into the operations of the machine's layers, for rules.py --inputs.

    python capture.py MODEL_DIR PROGRAMS.jsonl TOKENS_DIR OUT.npz NAME:POSITIONS:STEPS:LAST ... [--device cuda|cpu]

The tokens of finished runs (TOKENS_DIR/NAME.npz) go through the first 11 layers again, one at a time.  At POSITIONS random positions before LAST the inputs of all
matrices and norms and the windows of the convolutions are kept, and at STEPS of them whole recurrent steps: query, key, value, decay and write numbers, old state.
Everything is kept as bit patterns.  (Uses the harness of the real runs, ../../runs.)"""
import argparse
import collections
import json
import os
import sys

import numpy as np
import torch
from transformers import DynamicCache
from transformers.models.qwen3_5 import modeling_qwen3_5 as q

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", d) for d in ("realrun", "runs")]
import run_real as RR  # noqa: E402
from run_common import CLOSE, states_of  # noqa: E402

ap = argparse.ArgumentParser()
for k in ("model", "programs", "tokens", "out"):
    ap.add_argument(k)
ap.add_argument("runs", nargs="+")
ap.add_argument("--device", default="cuda")
a = ap.parse_args()
bits = lambda t: t.detach().to("cpu").contiguous().view(torch.int16).numpy().view(np.uint16).copy()      # noqa: E731

r = RR.Real(a.model, dev=a.device)
keep, whole, cur = False, False, 0
got = collections.defaultdict(list)
window = [collections.deque(maxlen=4) for _ in range(RR.N)]


def pre(name):
    def f(m, i):
        if keep:
            got[name].append(bits(i[0][0, -1]))
    return f


def number(name):
    def f(m, i, o):
        if whole:
            got[name].append(bits(o[0, -1]))
    return f


def lines(L):
    def f(m, i, o):
        global cur
        cur = L
        window[L].append(o[0, -1])
        if keep:
            got[f"L{L}.window"].append(np.stack([bits(x) for x in window[L]], 1))
    return f


for L, l in enumerate(r.lm.layers[: RR.N]):
    m, f = l.linear_attn, l.mlp
    m.in_proj_qkv.register_forward_pre_hook(pre(f"L{L}.n1"))
    m.out_proj.register_forward_pre_hook(pre(f"L{L}.out"))
    f.gate_proj.register_forward_pre_hook(pre(f"L{L}.n2"))
    f.down_proj.register_forward_pre_hook(pre(f"L{L}.down"))
    l.input_layernorm.register_forward_pre_hook(pre("stream"))
    l.post_attention_layernorm.register_forward_pre_hook(pre("stream"))
    m.in_proj_qkv.register_forward_hook(lines(L))
    m.in_proj_a.register_forward_hook(number(f"L{L}.step.a"))
    m.in_proj_b.register_forward_hook(number(f"L{L}.step.b"))
rule = q.torch_recurrent_gated_delta_rule


def step(query, key, value, **kw):
    if whole:
        for k, t in (("Q", query), ("K", key), ("V", value)):
            got[f"L{cur}.step.{k}"].append(bits(t[0, 0]))
        S = kw["initial_state"][0]
        assert S.dtype == torch.float32
        got[f"L{cur}.step.S"].append(S.cpu().numpy().copy())
    return rule(query, key, value, **kw)


q.torch_recurrent_gated_delta_rule = step
progs = {p["name"]: p for p in map(json.loads, open(a.programs))}
rng = np.random.default_rng(7)
where = []
with torch.no_grad():
    for run in a.runs:
        name, n, s, last = run.split(":")
        p, ids = progs[name], np.load(os.path.join(a.tokens, name + ".npz"))["ids"]
        n0 = len(p.get("prefix", [CLOSE]))
        end = min(int(last), len(ids))
        at = np.sort(rng.choice(np.arange(n0 + 3, end), int(n), replace=False))
        big = set(rng.choice(at, int(s), replace=False).tolist())
        cache = DynamicCache(config=r.cfg)
        x = torch.from_numpy(np.asarray(ids[:end])).to(a.device)
        for i in range(end):
            if i == n0:
                r.inject(cache, [states_of(p)])
            keep, whole = i in at, i in big
            r.layers(x[None, i:i + 1], cache, lambda *_: None)
        where += [[name, int(i), int(i in big)] for i in at]
        print(name, "positions", len(at), "whole steps", len(big), "of the first", end, flush=True)
np.savez_compressed(a.out, positions=np.array(json.dumps(where)), **{k: np.stack(v) for k, v in got.items()})
print({k: np.stack(v).shape for k, v in got.items() if k[:2] in ("L0", "st")}, os.path.getsize(a.out))
