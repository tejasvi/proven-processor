"""Read the feed-forward weights of the machine's layers from the model file (header and raw bytes only) and store the non-zero
numbers unit by unit.

usage: dump_raw.py MODEL_DIR OUT.json
Output: for each layer a list of units [unit index, output column, output pattern, [[column, pattern]..] up row, [[column, pattern]..] gate row];
columns are counted from the first machine column.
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


res, total = {}, 0
for layer in range(11):
    p = f"model.layers.{layer}.mlp."
    gate, up, down = tensor(p + "gate_proj.weight"), tensor(p + "up_proj.weight"), tensor(p + "down_proj.weight")
    assert not (np.isin(gate, [0x8000]).any() or np.isin(up, [0x8000]).any() or np.isin(down, [0x8000]).any()), "minus zero"
    rows = {}
    for key, m in (("g", gate), ("u", up), ("d", down.T)):
        r, c = np.nonzero(m)
        assert (c >= OFF).all(), (layer, key, "a number outside the machine columns")
        for i, j, v in zip(r.tolist(), (c - OFF).tolist(), m[r, c].tolist()):
            rows.setdefault(i, {"g": [], "u": [], "d": []})[key].append([j, v])
        total += len(r)
    units = []
    for i in sorted(rows):
        d = rows[i]["d"]
        assert len(d) == 1, (layer, i, d)
        units.append([i, d[0][0], d[0][1], rows[i]["u"], rows[i]["g"]])
    assert [u[0] for u in units] == list(range(len(units))), "units are not stored without gaps"
    res[layer] = units
    print(layer, len(units), "units")
json.dump(res, open(out, "w"), separators=(",", ":"))
print("numbers in the feed-forward parts", total)
