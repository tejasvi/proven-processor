"""Read the machine's layers out of the published weight files with nothing but numpy.

usage: read_file.py MODEL_DIR OUT.npz [N_LAYERS]

The safetensors header is parsed by hand. Every tensor of layers 0 .. N_LAYERS-1 is stored sparsely as the 16-bit patterns of its
non-zero entries: arrays "<name>|idx" (flat index, int64), "<name>|pat" (uint16 bfloat16 pattern), "<name>|shape". A pattern 0x8000
(minus zero) is counted separately and never dropped silently.
The machine columns (from column 2560 on) of the embedding table and the final norm are stored in the same way.
"""
import json
import struct
import sys

import numpy as np


def header(path):
    with open(path, "rb") as f:
        n = struct.unpack("<Q", f.read(8))[0]
        h = json.loads(f.read(n))
    h.pop("__metadata__", None)
    return h, 8 + n


def tensor(path, h, base, name):
    """The raw 16-bit patterns of a bfloat16 tensor (memory-mapped)."""
    t = h[name]
    if t["dtype"] != "BF16":
        raise SystemExit(f"{name}: dtype {t['dtype']}")
    a, b = t["data_offsets"]
    m = np.memmap(path, dtype=np.uint16, mode="r", offset=base + a, shape=((b - a) // 2,))
    n = 1
    for s in t["shape"]:
        n *= s
    if n != m.size:
        raise SystemExit(f"{name}: size {m.size} does not fit shape {t['shape']}")
    return m, tuple(t["shape"])


def main():
    d, out = sys.argv[1:3]
    n_layers = int(sys.argv[3]) if len(sys.argv) > 3 else 11
    index = json.load(open(f"{d}/model.safetensors.index.json"))["weight_map"]
    heads = {}
    res, rows = {}, []
    for name in sorted(index):
        p = name.split(".")
        if not (p[1] == "layers" and int(p[2]) < n_layers):
            continue
        f = f"{d}/{index[name]}"
        if f not in heads:
            heads[f] = header(f)
        m, shape = tensor(f, *heads[f], name)
        m = np.asarray(m)
        nz = np.flatnonzero((m & 0x7FFF) != 0)
        mz = int(np.count_nonzero(m == 0x8000))
        res[name + "|idx"], res[name + "|pat"] = nz, m[nz]
        res[name + "|shape"] = np.array(shape)
        rows.append((name, shape, len(nz), mz))
        print(name, shape, "nonzero", len(nz), "minus zeros", mz, flush=True)
    # final norm and the machine columns of the embedding
    name = "model.norm.weight"
    f = f"{d}/{index[name]}"
    heads.setdefault(f, header(f)) if f in heads else heads.__setitem__(f, header(f))
    m, shape = tensor(f, *heads[f], name)
    res["norm"] = np.asarray(m)[2560:].copy()
    name = "model.embed_tokens.weight"
    f = f"{d}/{index[name]}"
    heads[f] = header(f)
    m, shape = tensor(f, *heads[f], name)
    m = m.reshape(shape)
    ii, jj, pp, mz = [], [], [], 0
    for a in range(0, shape[0], 8192):
        blk = np.asarray(m[a:a + 8192, 2560:])
        i, j = np.nonzero((blk & 0x7FFF) != 0)
        ii.append(i + a), jj.append(j + 2560), pp.append(blk[i, j])
        mz += int(np.count_nonzero(blk == 0x8000))
    res["embed|row"], res["embed|col"], res["embed|pat"] = map(np.concatenate, (ii, jj, pp))
    res["embed|shape"] = np.array(shape)
    print("embedding", shape, "nonzero in the machine columns", len(res["embed|row"]), "minus zeros", mz)
    # rows of the machine tokens must be zero in the text columns
    q = np.asarray(m[248320:, :2560])
    print("machine and padding rows: nonzero in the text columns", int(np.count_nonzero(q & 0x7FFF)))
    np.savez(out, **res)
    print("nonzero in all layers", sum(r[2] for r in rows), "minus zeros", sum(r[3] for r in rows), "tensors", len(rows))


main()
