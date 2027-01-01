"""Names for the parts of the circuit, from the original project's compiler, and a check that its output is the published file.

    python names.py AUTHOR_DIR MODEL_DIR circuit.npz OUT_DIR

Builds the circuit with the original code (with the text bridge), emits the eleven layers, compares them number by number with the
published ones, and writes UNITS.tsv (layer, unit, name of the value it adds to, coefficient) and HEADNAMES.tsv.  Names only: no claim
rests on this file."""
import json
import os
import sys

import numpy as np

sys.path.insert(0, sys.argv[1])
import torch  # noqa: E402
from chipformer.q35.emit import Layout, allocate, emit_layers  # noqa: E402
from chipformer.q35.ir import FFN, Head, Target  # noqa: E402
from chipformer.q35.merge import pick_hidden  # noqa: E402
from chipformer.rv import bridge as BR  # noqa: E402
from chipformer.rv import core  # noqa: E402

model, npz, out = sys.argv[2:5]
tc = json.load(open(os.path.join(model, "config.json")))
T = BR.Text(os.path.join(model, "tokenizer.json"))
meta = json.load(open(os.path.join(model, "chipformer.json")))
# the tokenizer of the merged model also names the machine's tokens; only the text part counts here
T.n = min(T.n, meta["chip_token_offset"])
c = core.build(Target(tc["linear_num_key_heads"], tc["linear_num_value_heads"], tc["intermediate_size"]), T)
keep = set(c.keep)
alloc = allocate(c, None, keep, tc["intermediate_size"])
hidden, m = pick_hidden(2560, 1 + alloc.n_slots)
lay = Layout(hidden=hidden, off=2560, m=m, slots=alloc.slots)
print("stats", c.stats(), "slots", alloc.n_slots, "hidden", hidden, "constant columns", m)
z = np.load(npz)
sd = emit_layers(c, lay, tc, 0, "model.", alloc, keep)
KEY = {"qkv": "linear_attn.in_proj_qkv.weight", "z": "linear_attn.in_proj_z.weight", "a": "linear_attn.in_proj_a.weight",
       "b": "linear_attn.in_proj_b.weight", "out": "linear_attn.out_proj.weight", "gate": "mlp.gate_proj.weight", "up": "mlp.up_proj.weight",
       "down": "mlp.down_proj.weight"}
nd = 0
for L in range(11):
    for k, n in KEY.items():
        w = sd[f"model.layers.{L}.{n}"].to(torch.bfloat16).view(torch.int16).numpy().view(np.uint16)
        r, cc = np.nonzero(w & 0x7FFF)
        p = z[f"L{L}.{k}.ptr"]
        same = len(r) == p[-1] and (cc == z[f"L{L}.{k}.col"]).all() and (np.repeat(np.arange(len(p) - 1), np.diff(p)) == r).all() \
            and (w[r, cc] == z[f"L{L}.{k}.val"]).all()
        nd += not same
        if not same:
            print("differs:", L, k, len(r), p[-1])
    w = sd[f"model.layers.{L}.linear_attn.conv1d.weight"].to(torch.bfloat16).view(torch.int16).numpy().view(np.uint16).reshape(-1, 4)
    nd += not (w == z[f"L{L}.conv"]).all()
print("tensors that differ from the published file:", nd)

names = {d: c.dims[d].name for d in range(len(c.dims))}
exit_level = max(n.level for n in c.nodes if n.name.startswith("exit."))
with open(os.path.join(out, "UNITS.tsv"), "w") as f:
    f.write("layer\tunit\tname\tcoefficient\ta\tb\n")

    def show(e):
        return " ".join(f"{float(v):+g}*{names[d]}" for d, v in e.terms.items())

    for L in range(11):
        units = []
        for n in c.nodes:
            if isinstance(n, FFN) and n.level == 2 * L + 2:
                units += [(n.name, coef, show(a), show(b)) for coef, a, b in n.terms]
                if n.out in alloc.subtract:
                    units.append((f"handover {names[alloc.subtract[n.out]]} to {n.name}", -1, names[alloc.subtract[n.out]], "one"))
        units += [(f"clear {names[o]}", -1, names[o], "one") for o in alloc.clears.get(2 * L + 2, [])]
        if exit_level == 2 * L + 2:
            units += [(f"exit clear {names[d]}", -1, names[d], "one") for d in alloc.final if d not in keep]
            units += [(f"exit constant {i}", -1, "one", "one") for i in range(m)]
        assert len(units) == int(z[f"L{L}.unit"].sum()), (L, len(units), int(z[f"L{L}.unit"].sum()))
        for u, (nm, co, a, b) in enumerate(units):
            f.write(f"{L}\t{u}\t{nm}\t{float(co):g}\t{a}\t{b}\n")
with open(os.path.join(out, "HEADNAMES.tsv"), "w") as f:
    f.write("layer\tkey_head\tname\tvalue_heads\n")
    for L in range(11):
        for j, n in enumerate(x for x in c.nodes if isinstance(x, Head) and x.level == 2 * L + 1):
            f.write(f"{L}\t{j}\t{n.name}\t{len(n.vheads())}\n")
with open(os.path.join(out, "COLUMNS.tsv"), "w") as f:
    f.write("column\tnames in order of life\n")
    by = {}
    for d in range(1, len(c.dims)):
        by.setdefault(lay.dim(d), []).append((c.dims[d].level, names[d]))
    for col in sorted(by):
        f.write(f"{col}\t" + ", ".join(f"{nm}@{lv}" for lv, nm in sorted(by[col])) + "\n")
