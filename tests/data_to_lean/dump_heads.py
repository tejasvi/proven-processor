"""Read the attention weights of the machine's layers from the model file (header and raw bytes only) and store the non-zero numbers head by
head.

usage: dump_heads.py MODEL_DIR OUT.json
Output: for each layer a list of key heads; a key head is a list of rows [tag, index, taps, [[column, pattern]..]] with tag 0 query, 1 key,
2/3 value, 4/5 output gate, 6/7 decay, 8/9 write gate, 10/11 output, for the two value heads.  Everything outside these rows is checked to be 0,
and the constants of the layer (decay offset, decay scale, norm weights) are checked against their fixed values.
"""
import json
import mmap
import struct
import sys

import numpy as np

model, out = sys.argv[1:3]
OFF = json.load(open(f"{model}/chipformer.json"))["chip_dims_offset"]
index = json.load(open(f"{model}/model.safetensors.index.json"))["weight_map"]
files = {}


def tensor(name):
    path = f"{model}/{index[name]}"
    if path not in files:
        f = open(path, "rb")
        n = struct.unpack("<Q", f.read(8))[0]
        files[path] = (json.loads(f.read(n)), 8 + n, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ))
    head, base, mm = files[path]
    h = head[name]
    assert h["dtype"] == "BF16", (name, h["dtype"])
    a, b = h["data_offsets"]
    return np.frombuffer(mm, dtype="<u2", count=(b - a) // 2, offset=base + a).reshape(h["shape"])


def rows(m):
    r, c = np.nonzero(m)
    assert (c >= OFF).all()
    d = {}
    for i, j, v in zip(r.tolist(), (c - OFF).tolist(), m[r, c].tolist()):
        d.setdefault(i, []).append([j, v])
    return d


ONE, M110 = 0x3F80, 0xC2DC
res, total, consts = {}, 0, 0
for layer in range(11):
    p = f"model.layers.{layer}."
    qkv, conv = tensor(p + "linear_attn.in_proj_qkv.weight"), tensor(p + "linear_attn.conv1d.weight")
    z, a, b = (tensor(p + f"linear_attn.in_proj_{x}.weight") for x in "zab")
    o = tensor(p + "linear_attn.out_proj.weight")
    assert (tensor(p + "linear_attn.dt_bias") == M110).all() and not tensor(p + "linear_attn.A_log").any()
    assert (tensor(p + "linear_attn.norm.weight") == ONE).all()
    assert not tensor(p + "input_layernorm.weight").any() and not tensor(p + "post_attention_layernorm.weight").any()
    consts += tensor(p + "linear_attn.dt_bias").size + tensor(p + "linear_attn.norm.weight").size
    for m in (qkv, conv, z, a, b, o):
        assert not (m == 0x8000).any(), "minus zero"
        total += int((m != 0).sum())
    conv = conv[:, 0, ::-1]  # the weight of the latest position first
    qkv, z, a, b = rows(qkv), rows(z), rows(a), rows(b)
    r, c = np.nonzero(o)
    assert (r >= OFF).all()
    od = {}
    for i, j, v in zip((r - OFF).tolist(), c.tolist(), o[r, c].tolist()):
        od.setdefault(j, []).append([i, v])
    heads, seen = [], 0
    for j in range(16):
        h = []
        for tag, base in ((0, 128 * j), (1, 2048 + 128 * j)):
            for i in range(128):
                e, t = qkv.get(base + i, []), conv[base + i].tolist()
                if e or any(t):
                    h.append([tag, i, t, e])
                    seen += len(e) + sum(x != 0 for x in t)
        for x in (0, 1):
            vh = 2 * j + x
            part = []
            for i in range(128):
                e, t = qkv.get(4096 + 128 * vh + i, []), conv[4096 + 128 * vh + i].tolist()
                if e or any(t):
                    part.append([2 + x, i, t, e])
                    seen += len(e) + sum(y != 0 for y in t)
            for i in range(128):
                e = z.get(128 * vh + i, [])
                if e:
                    part.append([4 + x, i, [], e])
                    seen += len(e)
            ea, eb = a.get(vh, []), b.get(vh, [])
            outs = [[10 + x, i, [], od[128 * vh + i]] for i in range(128) if 128 * vh + i in od]
            if part or ea or eb or outs:
                part += [[6 + x, 0, [], ea], [8 + x, 0, [], eb]] + outs
                seen += len(ea) + len(eb) + sum(len(y[3]) for y in outs)
                h += part
        if h:
            assert len(heads) == j, "a gap between used heads"
            heads.append(h)
    res[layer] = heads
    n_all = sum(int((m != 0).sum()) for m in (tensor(p + f"linear_attn.{x}.weight") for x in ("in_proj_qkv", "conv1d", "in_proj_z", "in_proj_a", "in_proj_b", "out_proj")))
    print(layer, len(heads), "heads", seen, "numbers", n_all)
    assert seen == n_all
json.dump(res, open(out, "w"), separators=(",", ":"))
print("numbers in the attention parts", total, "and constants", consts)
