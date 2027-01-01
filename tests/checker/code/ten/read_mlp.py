"""Independent reader: every non-zero 16-bit pattern of the feed-forward matrices of chosen layers, straight from the bytes of the
weight files.  Only the safetensors header (8-byte length + JSON) and the raw little-endian 16-bit words are used.

usage: python3 -I read_mlp.py MODEL_DIR OUT_DIR FIRST_LAYER LAST_LAYER
writes OUT_DIR/file_L.txt: one line per hidden unit (row of gate_proj / up_proj, column of down_proj) that has any non-zero number:
  unit TAB down entries TAB up entries TAB gate entries       an entry is column:pattern (column counted in the 3,968 of the file, pattern decimal)
and OUT_DIR/report.txt with counts and everything unexpected.
"""
import json, os, struct, sys
import numpy as np

model, out, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
os.makedirs(out, exist_ok=True)
rep = open(os.path.join(out, "report.txt"), "w")


def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    rep.write(s + "\n")


# every tensor of every file, from the headers themselves (not from the index)
where = {}
for name in sorted(os.listdir(model)):
    if not name.endswith(".safetensors"):
        continue
    p = os.path.join(model, name)
    with open(p, "rb") as f:
        n = struct.unpack("<Q", f.read(8))[0]
        head = json.loads(f.read(n))
    size = os.path.getsize(p)
    end = 0
    for k, h in head.items():
        if k == "__metadata__":
            continue
        assert k not in where, ("tensor twice", k)
        a, b = h["data_offsets"]
        assert 0 <= a <= b and 8 + n + b <= size, (k, h)
        cnt = 1
        for d in h["shape"]:
            cnt *= d
        width = {"BF16": 2, "F32": 4, "F16": 2, "I64": 8}[h["dtype"]]
        assert b - a == cnt * width, (k, h)
        where[k] = (p, 8 + n + a, h["dtype"], h["shape"])
        end = max(end, b)
    assert 8 + n + end == size, ("bytes behind the last tensor", name, size - 8 - n - end)
say("tensors in the headers", len(where))


def load(k):
    p, off, dt, shape = where[k]
    assert dt == "BF16", (k, dt)
    with open(p, "rb") as f:
        f.seek(off)
        cnt = int(np.prod(shape))
        raw = f.read(2 * cnt)
    assert len(raw) == 2 * cnt
    return np.frombuffer(raw, dtype="<u2").reshape(shape)


for L in range(lo, hi + 1):
    pre = f"model.layers.{L}."
    names = sorted(k for k in where if k.startswith(pre))
    say("layer", L, "tensors:", " ".join(f"{k[len(pre):]}{where[k][3]}" for k in names))
    extra = [k for k in names if ".mlp." in k and k[len(pre):] not in ("mlp.gate_proj.weight", "mlp.up_proj.weight", "mlp.down_proj.weight")]
    say("layer", L, "other tensors in the feed-forward part:", extra)
    for nm in ("post_attention_layernorm.weight", "input_layernorm.weight"):
        w = load(pre + nm)
        say("layer", L, nm, "patterns that occur:", sorted(set(w.tolist())))
    G, U, D = load(pre + "mlp.gate_proj.weight"), load(pre + "mlp.up_proj.weight"), load(pre + "mlp.down_proj.weight")
    say("layer", L, "shapes", G.shape, U.shape, D.shape)
    mz = [int((M == 0x8000).sum()) for M in (G, U, D)]
    say("layer", L, "patterns 0x8000 (minus zero):", mz)
    unit = {}
    for key, M in (("g", G), ("u", U)):
        r, c = np.nonzero(M)
        for i, j in zip(r.tolist(), c.tolist()):
            unit.setdefault(i, {"g": [], "u": [], "d": []})[key].append((j, int(M[i, j])))
    r, c = np.nonzero(D)
    for i, j in zip(r.tolist(), c.tolist()):
        unit.setdefault(j, {"g": [], "u": [], "d": []})["d"].append((i, int(D[i, j])))
    nz = [int(np.count_nonzero(M)) for M in (G, U, D)]
    kept = [sum(len(v[k]) for v in unit.values()) for k in "gud"]
    assert nz == kept
    text = [sum(1 for v in unit.values() for (j, _) in v[k] if j < 2560) for k in "gud"]
    odd = [i for i, v in unit.items() if len(v["d"]) != 1 or not v["u"] or not v["g"]]
    say("layer", L, "non-zeros gate/up/down", nz, "in columns below 2560:", text, "units", len(unit), "first/last row", min(unit, default=None), max(unit, default=None),
        "units without exactly one output or with an empty input row:", len(odd), odd[:5])
    with open(os.path.join(out, f"file_{L}.txt"), "w") as f:
        for i in sorted(unit):
            v = unit[i]
            f.write("\t".join([str(i)] + [" ".join(f"{a}:{b}" for a, b in sorted(v[k])) for k in "dug"]) + "\n")
rep.close()
