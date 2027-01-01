#!/usr/bin/env python3
"""check_reads.py MODEL_DIR   what do the 32 original layers read from the 1,408 machine columns beside the gates?  Counts the numbers that are not 0 in the machine columns of all their other
input rows, and in the machine columns of the rows of their output matrices (what they could write there)."""
import json
import mmap
import struct
import sys

import numpy as np

model = sys.argv[1]
cfg = json.load(open(f"{model}/config.json"))
index = json.load(open(f"{model}/model.safetensors.index.json"))["weight_map"]
kinds = cfg["layer_types"]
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


sums = {}


def count(what, part):
    v = part & 0x7FFF
    bad = v[(v >> 7) == 255].size  # infinite or undefined numbers
    n, nz, b = sums.get(what, (0, 0, 0))
    sums[what] = (n + v.size, nz + int(np.count_nonzero(v)), b + bad)


for i in range(11, 43):
    p = f"model.layers.{i}."
    if kinds[i] == "linear_attention":
        for name in ("in_proj_qkv", "in_proj_a", "in_proj_b"):
            count(f"read: {name}, machine columns", tensor(p + f"linear_attn.{name}.weight")[:, 2560:])
        out = tensor(p + "linear_attn.out_proj.weight")
    else:
        q = tensor(p + "self_attn.q_proj.weight").reshape(16, 2, 256, 3968)
        count("read: q_proj without its gate rows, machine columns", q[:, 0, :, 2560:])
        for name in ("k_proj", "v_proj"):
            count(f"read: {name}, machine columns", tensor(p + f"self_attn.{name}.weight")[:, 2560:])
        out = tensor(p + "self_attn.o_proj.weight")
    count("write: out_proj or o_proj, machine columns", out[2560:])
    count("write: down_proj, machine columns", tensor(p + "mlp.down_proj.weight")[2560:])
    for name in sorted(index):
        if name.startswith(p):
            path = index[name]
            if tensor.__name__ and files.get(f"{model}/{path}", ({},))[0].get(name, {}).get("dtype") == "BF16":
                count("all stored numbers of the 32 layers", tensor(name))
for what, (n, nz, bad) in sums.items():
    print(f"{what}: {n:,} numbers, {nz:,} not 0, {bad} infinite or undefined")
