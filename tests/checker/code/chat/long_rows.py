"""Long calls, tokens 84 to 140 of each: do the lines of the definition have a witness?  The norm's line lets a result below 2^-126 be any number below 2^-126, so also 0.  For every part of every layer: all rows must fit the recorded normed stream,
or all rows must fit the same stream with the numbers below 2^-126 replaced by 0.   usage: python3 long_rows.py MODEL_DIR RUN_CODE_DIR CHATS.json cpu|cuda NAME..."""
import json, sys
import torch
sys.path.insert(0, sys.argv[2])
import exact32_chat as exact32
from exact32_chat import matrix, rows
from real11 import Real
r = Real(sys.argv[1], sys.argv[4])
now = dict(p=0)
part, need0, nofit, looked, tiny_parts, per = {}, 0, 0, 0, 0, {}


def wrong(key, W, x, out):
    c, ro, w, R = matrix(key, W)
    exact32.stat.clear(); exact32.first.clear()
    rows("x", w * x.double()[c], ro, R, out)
    return exact32.stat["x"]["wrong"]


def hook(L, name, half):
    def f(m, i, o):
        global looked
        if not 84 <= now["p"] <= 140:
            return
        x = i[0][0, 0]
        tiny = (x != 0) & (x.double().abs() < 2.0 ** -126)
        a = wrong((L, name), m.weight.T, x, o[0, 0])
        b = wrong((L, name), m.weight.T, torch.where(tiny, torch.zeros_like(x), x), o[0, 0]) if bool(tiny.any()) else a
        looked += o.shape[-1]
        if L in (1,) and bool(tiny.any()):
            per.setdefault((L, name), {}).setdefault(now["p"], (a, b))
        part.setdefault((L, half), []).append((name, a, b, int(tiny.sum())))
    return f


for L, l in enumerate(r.layers):
    for n in ("in_proj_qkv", "in_proj_z", "in_proj_a", "in_proj_b"):
        getattr(l.linear_attn, n).register_forward_hook(hook(L, n, "attention"))
    l.linear_attn.out_proj.register_forward_hook(hook(L, "out_proj", "output"))
    for n in ("gate_proj", "up_proj"):
        getattr(l.mlp, n).register_forward_hook(hook(L, n, "units"))
    l.mlp.down_proj.register_forward_hook(hook(L, "down_proj", "down"))
d = json.load(open(sys.argv[3]))
with torch.no_grad():
    for c in d["conversations"]:
        if c["name"] not in sys.argv[5:]:
            continue
        ca = r.cache()
        for t in c["prompt"][-4:]:
            r.step(torch.tensor([t]), ca)
        for S_ in ca.layers:
            if hasattr(S_, "recurrent_states"):
                S_.recurrent_states[0].zero_()
        op = c["tokens"].index(248058)
        n0 = nf = tp = pr = 0
        for p, t in enumerate(c["tokens"][op:]):
            if t >= 248320 or p > 140:
                break
            now["p"] = p
            part.clear()
            r.step(torch.tensor([t]), ca)
            for k, v in part.items():
                pr += 1
                tp += any(z for _, _, _, z in v)
                as_is, zero = all(a == 0 for _, a, _, _ in v), all(b == 0 for _, _, b, _ in v)
                n0 += zero and not as_is
                nf += not zero and not as_is
        print(c["name"], "call followed to token", p - 1, "; parts of layers looked at", pr, "with a factor below 2^-126", tp, "; fit only with this factor read as 0:", n0, "; fit in neither way:", nf, flush=True)
print("device", sys.argv[4], torch.__version__, torch.backends.cpu.get_cpu_capability(), "; results of rows looked at", looked)
for k, v in per.items():
    print(k, "token of the call: (wrong with the recorded factor, wrong with 0)", v)
