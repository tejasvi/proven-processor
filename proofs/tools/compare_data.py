#!/usr/bin/env python3
"""compare_data.py MODEL_DIR [LOG_DIR]   Are the numbers that the theorems are about those of the published model file?

MODEL_DIR holds the weight files of Qwen3.5-4B-Qwenputer (tests/fetch_model.sh fetches them); LOG_DIR (default: log) holds data_units.txt and data_heads.txt, which Lean printed
(lake env lean tools/PrintData.lean).  The weight files are read byte by byte, without any library for them.  Every number of the eleven layers that is not 0 has to stand in Lean once, in its place,
with the same 16 bits, and Lean may hold nothing else; the numbers that Lean treats as constants of the layer type have to have that value everywhere.  Row and head numbers, part numbers and tags have
to be those that the definitions in Lean read, and the file has to hold the fourteen tensors of a layer and no others, without infinities.  The rows of the vocabulary, the 32 original layers and the last
norm are not compared here but by another program.  Needs numpy; about a minute, 3 GB of memory."""
import json
import os
import struct
import sys

import numpy as np

model, log = sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else "log"
LAYERS, TEXT, MACHINE, HEAD = 11, 2560, 1408, 128

where = {}
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        path = os.path.join(model, name)
        with open(path, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            for key, t in json.loads(f.read(n)).items():
                if key != "__metadata__":
                    assert key not in where, ("stands twice in the files", key)
                    where[key] = (path, 8 + n + t["data_offsets"][0], t["dtype"], tuple(t["shape"]))


def load(key):
    path, at, kind, shape = where[key]
    assert kind == "BF16", (key, kind)
    return np.memmap(path, dtype="<u2", mode="r", offset=at, shape=shape)


def value(pattern):
    """a 16-bit number as a 32-bit one"""
    return np.frombuffer(np.array([pattern << 16], dtype="<u4").tobytes(), dtype="<f4")[0]


def stored(key, m):
    """all numbers of a matrix that are not 0: {(tensor, row, column): pattern}"""
    r, c = np.nonzero((m & 0x7FFF) != 0)
    return {(key, int(a), int(b)): int(p) for a, b, p in zip(r, c, m[r, c])}


def split(s):
    return [tuple(map(int, e.split(":"))) for e in s.split(" ") if e]


# what Lean holds, written as places in the file
lean, twice, zeros = [dict() for _ in range(LAYERS)], 0, 0


def put(layer, tensor, row, column, pattern):
    global twice, zeros
    if pattern & 0x7FFF == 0:
        zeros += 1
        return
    k = (tensor, row, column)
    twice += k in lean[layer]
    lean[layer][k] = pattern


def need(ok, *what):
    if not ok:
        sys.exit("NOT THE SAME: " + " ".join(map(str, what)))


for line in open(os.path.join(log, "data_units.txt")):
    part, unit, down, up, gate = line.rstrip("\n").split("\t")
    need(int(part) in range(2, 2 * LAYERS + 1, 2) and int(unit) < 9216, "a unit that the theorems do not read: part", part, "unit", unit)
    need(all(c < MACHINE and p & 0x7FFF for row in (down, up, gate) for c, p in split(row)), "a column or a number out of range: part", part, "unit", unit)
    layer, unit = (int(part) - 2) // 2, int(unit)
    for c, p in split(down):
        put(layer, "mlp.down_proj.weight", TEXT + c, unit, p)
    for c, p in split(up):
        put(layer, "mlp.up_proj.weight", unit, TEXT + c, p)
    for c, p in split(gate):
        put(layer, "mlp.gate_proj.weight", unit, TEXT + c, p)
rows = set()
for line in open(os.path.join(log, "data_heads.txt")):
    part, j, tag, i, taps, es = line.rstrip("\n").split("\t")
    layer, j, tag, i = (int(part) - 1) // 2, int(j), int(tag), int(i)
    w = tag % 2  # first or second value head of the key head
    # a row number of 128 or more would be a place in the next head of the file, but no place in Lean
    need(int(part) in range(1, 2 * LAYERS, 2) and j < 16 and tag < 12 and i < HEAD, "a row that the theorems do not read: part", part, "head", j, "tag", tag, "row", i)
    need(tag not in (6, 7, 8, 9) or i == 0, "a second row for a decay or a write gate: part", part, "head", j, "tag", tag, "row", i)
    need((part, j, tag, i) not in rows, "two rows with one number: part", part, "head", j, "tag", tag, "row", i)
    rows.add((part, j, tag, i))
    need(len(taps.split(",")) == 4 and (tag < 4 or taps == "0,0,0,0"), "weights of a convolution where there is none: part", part, "head", j, "tag", tag, "row", i)
    need(all(c < MACHINE and p & 0x7FFF for c, p in split(es)), "a column or a number out of range: part", part, "head", j, "tag", tag, "row", i)
    if tag < 4:  # query, key, two values: a row of in_proj_qkv, and the convolution of its channel, the newest position last
        row = [j * HEAD, 2048 + j * HEAD, 4096 + 2 * j * HEAD, 4096 + (2 * j + 1) * HEAD][tag] + i
        for c, p in split(es):
            put(layer, "linear_attn.in_proj_qkv.weight", row, TEXT + c, p)
        for t, p in enumerate(map(int, taps.split(","))):
            put(layer, "linear_attn.conv1d.weight", row, 3 - t, p)
    else:
        for c, p in split(es):
            if tag in (4, 5):
                put(layer, "linear_attn.in_proj_z.weight", (2 * j + w) * HEAD + i, TEXT + c, p)
            elif tag in (6, 7, 8, 9):
                put(layer, "linear_attn.in_proj_a.weight" if tag < 8 else "linear_attn.in_proj_b.weight", 2 * j + w, TEXT + c, p)
            else:
                put(layer, "linear_attn.out_proj.weight", TEXT + c, (2 * j + w) * HEAD + i, p)

CONST = {"linear_attn.A_log": 0.0, "linear_attn.dt_bias": -110.0, "linear_attn.norm.weight": 1.0, "input_layernorm.weight": 0.0, "post_attention_layernorm.weight": 0.0}
WIDTH = TEXT + MACHINE
SHAPES = {"linear_attn.in_proj_qkv.weight": (8192, WIDTH), "linear_attn.conv1d.weight": (8192, 1, 4), "linear_attn.in_proj_z.weight": (4096, WIDTH), "linear_attn.in_proj_a.weight": (32, WIDTH),
          "linear_attn.in_proj_b.weight": (32, WIDTH), "linear_attn.out_proj.weight": (WIDTH, 4096), "linear_attn.A_log": (32,), "linear_attn.dt_bias": (32,), "linear_attn.norm.weight": (HEAD,),
          "input_layernorm.weight": (WIDTH,), "post_attention_layernorm.weight": (WIDTH,), "mlp.gate_proj.weight": (9216, WIDTH), "mlp.up_proj.weight": (9216, WIDTH), "mlp.down_proj.weight": (WIDTH, 9216)}
same = wrong = missing = more = constants = original = 0
ok = twice == 0
for layer in range(LAYERS):
    pre = f"model.layers.{layer}."
    file = {}
    have = {k[len(pre):]: where[k][3] for k in where if k.startswith(pre)}
    need(have == SHAPES, "layer", layer, "of the file has other tensors:", sorted(set(have.items()) ^ set(SHAPES.items())))
    for key in sorted(k for k in where if k.startswith(pre)):
        t, m = key[len(pre):], load(key)
        need(((m & 0x7F80) != 0x7F80).all(), key, "holds an infinity or no number")
        if t in CONST:
            assert all(value(int(p)) == CONST[t] for p in np.unique(m)), (key, "is not the constant", CONST[t])
            constants += int(m.size) if CONST[t] else 0
            continue
        if t == "linear_attn.conv1d.weight":
            m = m[:, 0, :]
        got = stored(t, m)
        original += sum(1 for (_, r, c) in got if t != "linear_attn.conv1d.weight" and (r if t in ("mlp.down_proj.weight", "linear_attn.out_proj.weight") else c) < TEXT)
        file.update(got)
    a = sum(1 for k, p in file.items() if lean[layer].get(k) == p)
    b = sum(1 for k, p in file.items() if k in lean[layer] and lean[layer][k] != p)
    c = sum(1 for k in file if k not in lean[layer])
    d = sum(1 for k in lean[layer] if k not in file)
    print(f"layer {layer:2}: {len(file):7,} numbers in the file, {len(lean[layer]):7,} in Lean, {a:7,} the same, {b} different, {c} only in the file, {d} only in Lean")
    same, wrong, missing, more = same + a, wrong + b, missing + c, more + d
ok = ok and wrong == missing == more == original == 0 and same > 0
print(f"{same:,} numbers the same; {constants:,} more are constants of the layer type with the expected value; {original} numbers in the columns of the original model")
print("THE SAME NUMBERS: the eleven layers that the theorems are about are those of this file" if ok else f"NOT THE SAME: {wrong} different, {missing} only in the file, {more} only in Lean, {twice} twice, {original} in original columns")
sys.exit(0 if ok else 1)
