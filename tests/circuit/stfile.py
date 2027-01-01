"""A minimal reader of safetensors files: header plus raw bytes.

A safetensors file is: 8 bytes (little-endian length n), n bytes of JSON (name -> dtype, shape, data_offsets), then the raw
data; offsets count from the end of the header.  Nothing else is needed, so no tensor library takes part in what is read.
bfloat16 numbers are returned as their 16-bit patterns (uint16): 1 sign bit, 8 exponent bits, 7 fraction bits.
"""
import json
import mmap
import os
import struct

import numpy as np

SIZES = {"BF16": 2, "F16": 2, "F32": 4, "F64": 8, "I64": 8, "I32": 4, "U8": 1}
TYPES = {"BF16": "<u2", "F16": "<u2", "F32": "<u4", "I64": "<i8", "I32": "<i4", "U8": "u1"}  # floats as bit patterns


class StFile:
    def __init__(self, path):
        self.path = path
        self.f = open(path, "rb")
        (n,) = struct.unpack("<Q", self.f.read(8))
        self.header = json.loads(self.f.read(n))
        self.meta = self.header.pop("__metadata__", {})
        self.base = 8 + n
        self.mm = mmap.mmap(self.f.fileno(), 0, access=mmap.ACCESS_READ)
        size = os.path.getsize(path)
        spans = []
        for name, h in self.header.items():
            a, b = h["data_offsets"]
            count = int(np.prod(h["shape"], dtype=np.int64)) if h["shape"] else 1
            if b - a != count * SIZES[h["dtype"]]:
                raise ValueError(f"{name}: {b - a} bytes for shape {h['shape']} of {h['dtype']}")
            spans.append((a, b))
        spans.sort()
        if spans:
            if spans[0][0] != 0 or any(p[1] != q[0] for p, q in zip(spans, spans[1:])) or self.base + spans[-1][1] != size:
                raise ValueError(f"{path}: the tensors do not tile the file exactly")

    def raw(self, name):
        """The tensor's numbers as bit patterns, a read-only view of the file."""
        h = self.header[name]
        a, b = h["data_offsets"]
        return np.frombuffer(self.mm, dtype=TYPES[h["dtype"]], count=(b - a) // SIZES[h["dtype"]],
                             offset=self.base + a).reshape(h["shape"])


class Checkpoint:
    """All files of a checkpoint folder, with every tensor found through the files' own headers (the index is only compared)."""

    def __init__(self, folder):
        self.folder = folder
        names = sorted(n for n in os.listdir(folder) if n.endswith(".safetensors"))
        self.files = {n: StFile(os.path.join(folder, n)) for n in names}
        self.where = {}
        for n, f in self.files.items():
            for t in f.header:
                if t in self.where:
                    raise ValueError(f"{t} stands in two files")
                self.where[t] = n
        idx = os.path.join(folder, "model.safetensors.index.json")
        if os.path.exists(idx):
            wm = json.load(open(idx))["weight_map"]
            if wm != self.where:
                raise ValueError("the index and the file headers disagree")

    def names(self):
        return sorted(self.where)

    def dtype(self, name):
        return self.files[self.where[name]].header[name]["dtype"]

    def shape(self, name):
        return tuple(self.files[self.where[name]].header[name]["shape"])

    def raw(self, name):
        return self.files[self.where[name]].raw(name)


def bf16_value(bits):
    """Bit patterns -> exact values as float64 (every bfloat16 number is a float64 number)."""
    b = np.asarray(bits, dtype=np.uint16)
    return (b.astype(np.uint32) << 16).view(np.float32).astype(np.float64)


def bf16_parts(bits):
    """Bit patterns -> (m, e) with value = m * 2^e and m odd (or 0, 0): the exact dyadic number.  Infinities raise."""
    b = np.asarray(bits, dtype=np.uint16).astype(np.int64)
    s, ex, fr = b >> 15, b >> 7 & 0xFF, b & 0x7F
    if (ex == 0xFF).any():
        raise ValueError("an infinity or NaN")
    m = np.where(ex == 0, fr, fr + 128)
    e = np.where(ex == 0, 1, ex) - 127 - 7
    for k in (4, 2, 1):
        low = (m != 0) & (m & ((1 << k) - 1) == 0)
        m, e = np.where(low, m >> k, m), np.where(low, e + k, e)
    e = np.where(m == 0, 0, e)
    return np.where(s == 1, -m, m).astype(np.int32), e.astype(np.int32)
