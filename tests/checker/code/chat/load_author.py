"""The author's loader against the states that the theorem asks for: `core.snapshot` and `hf.inject`, unchanged, write a parked machine into states that were full of noise before; every entry of every head is compared.
usage: python3 load_author.py AUTHOR_DIR MODEL_DIR FIRMWARE STATES.txt"""
import json, sys
from types import SimpleNamespace as N
sys.path.insert(0, sys.argv[1])
import torch
from pathlib import Path
from chipformer.q35.ir import Target
from chipformer.rv import bridge as BR, core, elf, hf, ref
model = Path(sys.argv[2])
cfg = json.loads((model / "config.json").read_text())
cfg = cfg.get("text_config", cfg)
kh, vh = cfg["linear_num_key_heads"], cfg["linear_num_value_heads"]
c = core.build(Target(kh, vh, cfg["intermediate_size"]), BR.Text(model / "tokenizer.json"))
m = ref.Machine.from_program(elf.program(sys.argv[3]))
BR.park(m)
core.snapshot(c, m)
torch.manual_seed(1)
L = c.n_layers()
cache = N(layers=[N(recurrent_states=[torch.randn(1, vh, 128, 128)]) for _ in range(L)])
noise = [l.recurrent_states[0].clone() for l in cache.layers]
hf.inject(c, cache)
want = {}
for ln in open(sys.argv[4]):
    f = ln.split()
    if f and f[0] == "S":
        l, j, x, r = map(int, f[1:5])
        t = want.setdefault((l, j, x), torch.zeros(128, 128, dtype=torch.float64))
        for e in f[5:]:
            k, v = e.split(":")
            a, _, b = v.partition("/")
            t[r, int(k)] = int(a) / int(b or 1)
written = {(2 * lay + 1, j): i for i, (lay, j) in hf.head_slots(c).items()}
print("heads that the loader writes", len(written), "layers", L, "value heads per key head", vh // kh, "; heads with entries in the statement", len(want))
bad = same = empty = 0
for (l, j), i in sorted(written.items()):
    nv = len(c.nodes[i].vheads())
    for x in range(nv):
        got = cache.layers[(l - 1) // 2].recurrent_states[0][0, j * (vh // kh) + x].double()
        exp = want.pop((l, j, x), torch.zeros(128, 128, dtype=torch.float64))
        if l in (13, 15, 19):  # `Written`: the row of a zero word (of 16 zero bytes) may be empty
            for r in range(128):
                if not got[r].any() and exp[r].any() and not exp[r, 2:].any():
                    exp[r] = 0
                    empty += 1
        d = int((got != exp).sum())
        same += got.numel() - d
        if d:
            bad += d
            r, k = [int(q) for q in (got != exp).nonzero()[0]]
            print("DIFFERENT part", l, "head", j, x, ":", d, "entries; first row", r, "column", k, "loader", float(got[r, k]), "statement", float(exp[r, k]), "rows", sorted({int(q) for q in (got != exp).nonzero()[:, 0]})[:12])
left = sum(int((a == b.recurrent_states[0]).flatten(2).all(-1).sum()) for a, b in zip(noise, cache.layers))
print("entries equal", same, "different", bad, "; rows of zero words left empty", empty, "; heads of the statement that the loader does not write", sorted(want), "; value heads that the loader left alone", left)
