"""Which columns can the attention part of a layer change at all?  Rows of linear_attn.out_proj.weight with a non-zero number, from the raw bytes,
against the columns that the Lean table T0 lets change between part l and part l + 1.
usage: python3 -I attn_columns.py MODEL_DIR LEAN_DIR"""
import json, os, struct, sys
import numpy as np
model, lean = sys.argv[1:3]
where = {}
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            for k, h in json.loads(f.read(n)).items():
                if k != "__metadata__":
                    where[k] = (p, 8 + n + h["data_offsets"][0], h["dtype"], h["shape"])


def load(k):
    p, off, dt, sh = where[k]
    assert dt == "BF16"
    with open(p, "rb") as f:
        f.seek(off)
        return np.frombuffer(f.read(2 * int(np.prod(sh))), dtype="<u2").reshape(sh)


own = {}
for line in open(f"{lean}/tables.txt"):
    f = line.split("\t")
    if f[0] == "own":
        own[int(f[1]), int(f[2])] = int(f[3])
for L in range(11):
    l = 2 * L + 1
    O = load(f"model.layers.{L}.linear_attn.out_proj.weight")
    rows = set((np.nonzero((O != 0).any(1))[0] - 2560).tolist())
    may = {s for s in range(1408) if own[l + 1, s] != own[l, s]}
    print(f"layer {L} attention (part {l}): columns written by out_proj {len(rows)}, below 2560: {sum(r < 0 for r in rows)}, columns that T0 lets change {len(may)}, "
          f"written but not allowed to change {sorted(rows - may)[:8]}, allowed but not written {sorted(may - rows)[:8]}")
# patterns with exponent 255 (infinity, not a number) or 0 (subnormal) among the stored numbers of the feed-forward parts
for L in range(4, 10):
    c = []
    for m in ("gate_proj", "up_proj", "down_proj"):
        w = load(f"model.layers.{L}.mlp.{m}.weight")
        e = w >> 7 & 255
        c.append((int((e == 255).sum()), int(((e == 0) & (w != 0)).sum())))
    print("layer", L, "gate/up/down (infinite or not a number, subnormal):", c)
