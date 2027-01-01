"""Long calls: what the library makes of products with a 16-bit input below 2^-126.   usage: python3 tiny_rows.py MODEL_DIR RUN_CODE_DIR CHATS.json NAME TOKENS cpu|cuda"""
import json, sys
import torch
sys.path.insert(0, sys.argv[2])
from real11 import Real
r = Real(sys.argv[1], sys.argv[6])
c = next(c for c in json.load(open(sys.argv[3]))["conversations"] if c["name"] == sys.argv[4])
T = {"t": 0}
seen = {}


def hook(L, name):
    def f(m, i, o):
        x = i[0][0, 0].double()
        tiny = (x != 0) & (x.abs() < 2.0 ** -126)
        if not bool(tiny.any()):
            return
        W = m.weight
        cols = tiny.nonzero().flatten()
        w = W[:, cols].double()
        hit = (w != 0).any(1).nonzero().flatten()
        for k in hit.tolist():
            row = W[k].double()
            on = (row != 0) & (x != 0)
            terms = (row * x)[on]
            exact, out = float(terms.sum()), float(o[0, 0, k].double())
            big = [(int(a), float(row[a]), float(x[a])) for a in cols.tolist() if row[a] != 0]
            key = (L, name)
            s = seen.setdefault(key, dict(rows=0, different=0, first=None, last=None, above=0))
            s["rows"] += 1
            prod = max(abs(b * d) for _, b, d in big)
            s["above"] += prod > 2.0 ** -126
            if out != exact and not (abs(exact) >= 2.0 ** -126 and abs(out - exact) <= abs(exact) / 256):
                s["different"] += 1
                if s["first"] is None:
                    s["first"] = dict(token=T["t"], row=k, inputs_below=[(a, b, d, d * 2.0 ** 126) for a, b, d in big][:3], terms=len(terms), exact=exact, exact_times_2_126=exact * 2.0 ** 126, library=out)
                s["last"] = T["t"]
    return f


for L, l in enumerate(r.layers):
    for n in ("in_proj_qkv", "in_proj_z", "in_proj_a", "in_proj_b", "out_proj"):
        getattr(l.linear_attn, n).register_forward_hook(hook(L, n))
    for n in ("gate_proj", "up_proj", "down_proj"):
        getattr(l.mlp, n).register_forward_hook(hook(L, n))
ca = r.cache()
with torch.no_grad():
    for t in c["prompt"][-4:]:
        r.step(torch.tensor([t]), ca)
    for S_ in ca.layers:                                           # an empty machine: states of 0 are enough to follow the counter of the caught text
        if hasattr(S_, "recurrent_states"):
            S_.recurrent_states[0].zero_()
    op = c["tokens"].index(248058)
    for p, t in enumerate(c["tokens"][op:op + int(sys.argv[5])]):
        if t >= 248320 or t == 248059:
            break
        T["t"] = p
        r.step(torch.tensor([t]), ca)
print("followed", p, "tokens of the call;", "device", sys.argv[6], torch.__version__, torch.backends.cpu.get_cpu_capability())
for k, v in seen.items():
    print(k, v)
