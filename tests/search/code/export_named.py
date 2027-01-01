"""Names for the parts of the circuit, from the public generator (run with the published tokenizer).

usage: export_named.py GENERATOR_DIR MODEL_DIR OUT_DIR

This script only gives NAMES. That the named circuit is the published file is checked by check_named.py, which does not use the
generator. Output (format: see FORMAT.md): values.tsv, units.tsv, heads.jsonl, layout.json.
"""
import json
import os
import re
import sys
from fractions import Fraction

gen_dir, model_dir, out = sys.argv[1:4]
sys.path.insert(0, gen_dir)
from chipformer.q35.emit import Layout, allocate, reads  # noqa: E402
from chipformer.q35.ir import FFN, Head, Target  # noqa: E402
from chipformer.rv import bridge, core  # noqa: E402

os.makedirs(out, exist_ok=True)
meta = json.load(open(f"{model_dir}/chipformer.json"))
tc = json.load(open(f"{model_dir}/config.json"))
text = bridge.Text(f"{model_dir}/tokenizer.json")
c = core.build(Target(tc["linear_num_key_heads"], tc["linear_num_value_heads"], tc["intermediate_size"]), text)
keep = set(c.keep)
al = allocate(c, None, keep, tc["intermediate_size"])
lay = Layout(hidden=tc["hidden_size"], off=meta["chip_dims_offset"], m=meta["ballast_dims"], slots=al.slots)


def num(x):
    f = Fraction(x)
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def form(e):
    """'id:coefficient' pairs; id 0 is the constant 1."""
    return " ".join(f"{d}:{num(w)}" for d, w in sorted(e.terms.items()))


# the generator uses the names mul.p10 .. mul.p15 twice: for products of nibbles and for "propagate" bits; the latter become mul.prop<k>
seen = {}
rename = {}
for d_, x in enumerate(c.dims):
    if re.fullmatch(r"mul\.p\d+", x.name) and x.level == 16:
        rename[d_] = "mul.prop" + x.name[5:]
    nm_ = rename.get(d_, x.name)
    assert nm_ not in seen, nm_
    seen[nm_] = d_
name_of = {d_: rename.get(d_, x.name) for d_, x in enumerate(c.dims)}
exit_level = max(n.level for n in c.nodes if n.name.startswith("exit."))
end = {}  # value -> sublayer in which it is taken out of its column
for new, old in al.subtract.items():
    end[old] = c.dims[new].level if c.dims[new].kind != "ffn" else next(n.level for n in c.nodes if isinstance(n, FFN)
                                                                        and n.out == new and not n.into)
for lvl, olds in al.clears.items():
    for o in olds:
        end[o] = lvl
for d in al.final:
    if d not in keep:
        end[d] = exit_level
born = {}
for d in range(1, len(c.dims)):
    born[d] = 0 if c.dims[d].kind == "token" else None
for n in c.nodes:
    if isinstance(n, FFN):
        if not n.into:
            born[n.out] = n.level
    else:
        for v in n.vheads():
            if not v.into:
                for _, d, _ in v.out:
                    born[d] = n.level
with open(f"{out}/values.tsv", "w") as f:
    f.write("id\tname\tkind\tborn\tcolumn\tend\n0\tone\tone\t0\t-\t-\n")
    for d in range(1, len(c.dims)):
        f.write(f"{d}\t{name_of[d]}\t{c.dims[d].kind}\t{born[d]}\t{lay.dim(d)}\t{end.get(d, 'kept')}\n")

n_layers = c.n_layers()
one = "0:1"
with open(f"{out}/units.tsv", "w") as f:
    f.write("layer\tunit\tnode\trole\tout\tcoef\ta\tb\n")
    for L in range(n_layers):
        u = 0
        for ni, n in enumerate(c.nodes):
            if not (isinstance(n, FFN) and n.level == 2 * L + 2):
                continue
            for co, a, b in n.terms:
                f.write(f"{L}\t{u}\t{rename.get(n.out, n.name)}\t{'add' if n.into else 'def'}\t{n.out}\t{num(co)}\t{form(a)}\t{form(b)}\n")
                u += 1
            if n.out in al.subtract:
                f.write(f"{L}\t{u}\t{rename.get(n.out, n.name)}\thandover\t{n.out}\t-1\t{al.subtract[n.out]}:1\t{one}\n")
                u += 1
        for o in al.clears.get(2 * L + 2, []):
            f.write(f"{L}\t{u}\tclear\tclear\t{o}\t-1\t{o}:1\t{one}\n")
            u += 1
        if exit_level == 2 * L + 2:
            for o in (d for d in al.final if d not in keep):
                f.write(f"{L}\t{u}\texit-clear\tclear\t{o}\t-1\t{o}:1\t{one}\n")
                u += 1
            for i in range(lay.m):
                f.write(f"{L}\t{u}\tballast-clear\tballast\t-{i}\t-1\t0:{num(Fraction(2) ** lay.log2_ballast)}\t{one}\n")
                u += 1
with open(f"{out}/heads.jsonl", "w") as f:
    for L in range(n_layers):
        j = 0
        for n in c.nodes:
            if not (isinstance(n, Head) and n.level == 2 * L + 1):
                continue
            ch = lambda c_: [form(c_.expr), [num(t) for t in c_.taps]]
            f.write(json.dumps({
                "layer": L, "key_head": j, "name": n.name, "rows": n.levels,
                "q": {i: ch(x) for i, x in n.q.items()}, "k": {i: ch(x) for i, x in n.k.items()},
                "value_heads": [{"v": {i: ch(x) for i, x in v.v.items()}, "a": form(v.a),
                                 "beta": None if v.beta is None else form(v.beta), "z": {i: form(e) for i, e in v.z.items()},
                                 "out": [[col, d, num(w)] for col, d, w in v.out], "adds": v.into}
                                for v in n.vheads()]}) + "\n")
            j += 1
json.dump({"hidden": lay.hidden, "text_columns": lay.off, "constant_columns": lay.m, "log2_constant": lay.log2_ballast,
           "layers": n_layers, "values": len(c.dims), "kept": sorted(keep), "code": [next(iter(e.terms)) for e in c.code],
           "tau": next(iter(c.tau.terms)), "mu": next(iter(c.mu.terms)), "tool_call": meta["tool_call"],
           "printable": meta["printable"], "first_machine_token": meta["chip_token_offset"]}, open(f"{out}/layout.json", "w"), indent=1)
print(c.stats(), "slots", al.n_slots)
