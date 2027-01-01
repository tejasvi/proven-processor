"""Name the parts of the published circuit: run the public generator with the published tokenizer, compare what it emits with the
published file bit for bit, and store the named circuit (values, units, heads, shared columns).

usage: named.py GENERATOR_DIR MODEL_DIR OUT_DIR
"""
import json
import os
import pickle
import sys
from fractions import Fraction

gen_dir, model_dir, out_dir = sys.argv[1:4]
sys.path.insert(0, gen_dir)
import numpy as np  # noqa: E402
import torch  # noqa: E402
from safetensors import safe_open  # noqa: E402

from chipformer.q35.emit import Layout, allocate, emit_layers  # noqa: E402
from chipformer.q35.ir import FFN, Head, Target  # noqa: E402
from chipformer.rv import bridge as BR  # noqa: E402
from chipformer.rv import core  # noqa: E402

os.makedirs(out_dir, exist_ok=True)
meta = json.load(open(f"{model_dir}/chipformer.json"))
tc = json.load(open(f"{model_dir}/config.json"))
T = BR.Text(f"{model_dir}/tokenizer.json")
c = core.build(Target(tc["linear_num_key_heads"], tc["linear_num_value_heads"], tc["intermediate_size"]), T)
print("circuit", c.stats(), "published", meta["circuit"], flush=True)
keep = set(c.keep)
alloc = allocate(c, None, keep, tc["intermediate_size"])
print("slots", alloc.n_slots, "published", meta["slots"], flush=True)
lay = Layout(hidden=tc["hidden_size"], off=meta["chip_dims_offset"], m=meta["ballast_dims"], slots=alloc.slots)
assert [lay.dim(next(iter(e.terms))) for e in c.code] == meta["code_dims"]
layers = emit_layers(c, lay, tc, 0, "model.", alloc, keep)
index = json.load(open(f"{model_dir}/model.safetensors.index.json"))["weight_map"]
want = sorted(k for k in index if k.startswith("model.layers.") and int(k.split(".")[2]) < c.n_layers())
assert sorted(layers) == want, (set(layers) ^ set(want))
rows, bad = [], 0
for k in want:
    with safe_open(f"{model_dir}/{index[k]}", "pt") as f:
        w = f.get_tensor(k)
    assert w.dtype == torch.bfloat16, (k, w.dtype)
    a = w.view(torch.int16)
    b = layers[k].to(torch.bfloat16).view(torch.int16)
    same = bool((a == b).all())
    nz = int((w != 0).sum())
    signed_zero = int(((w == 0) & (a != 0)).sum())
    rows.append((k, tuple(w.shape), nz, signed_zero, same))
    bad += not same
with open(f"{out_dir}/compare.tsv", "w") as f:
    f.write("tensor\tshape\tnonzero\tminus_zero\tequal_to_generator\n")
    for r in rows:
        f.write("\t".join(map(str, r)) + "\n")
print("tensors", len(rows), "different", bad, "nonzero in all", sum(r[2] for r in rows), "minus zeros", sum(r[3] for r in rows))
form = lambda e: [(int(d), Fraction(w)) for d, w in e.terms.items()]
chan = lambda ch: (form(ch.expr), tuple(ch.taps))
nodes = []
for n in c.nodes:
    if isinstance(n, FFN):
        nodes.append(("ffn", n.name, n.level, n.out, n.into, [(Fraction(co), form(a), form(b)) for co, a, b in n.terms]))
    else:
        vh = [dict(v={i: chan(x) for i, x in v.v.items()}, a=form(v.a), z={i: form(e) for i, e in v.z.items()},
                   out=[(int(col), int(d), Fraction(w)) for col, d, w in v.out], beta=None if v.beta is None else form(v.beta),
                   into=v.into) for v in n.vheads()]
        nodes.append(("head", n.name, n.level, {i: chan(x) for i, x in n.q.items()}, {i: chan(x) for i, x in n.k.items()}, vh,
                      n.levels))
dims = [(d.name, d.kind, d.level) for d in c.dims]
pickle.dump(dict(dims=dims, nodes=nodes, slots=dict(alloc.slots), subtract=dict(alloc.subtract), clears=dict(alloc.clears),
                 final=list(alloc.final), n_slots=alloc.n_slots, off=lay.off, m=lay.m, keep=sorted(keep),
                 one=0), open(f"{out_dir}/named.pkl", "wb"))
with open(f"{out_dir}/dims.tsv", "w") as f:
    f.write("id\tname\tkind\tlevel\tslot\n")
    for i, d in enumerate(dims):
        f.write(f"{i}\t{d[0]}\t{d[1]}\t{d[2]}\t{alloc.slots.get(i, '')}\n")
print("done")
