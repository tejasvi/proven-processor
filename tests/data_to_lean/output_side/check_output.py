#!/usr/bin/env python3
"""check_output.py MODEL_DIR ROWS_DIR [SEED]   compares the published weight files with the facts that the theorem on the next token uses (Chip/Say.lean, Chip/Rows.lean).

ROWS_DIR holds the vocabulary rows as Lean printed them from the definition `Chip.vrow` (96 compressed pieces, 1,408 numbers of 16 bits a row).
The files are read by their own headers, with no library for the format; every number is compared as its 16-bit pattern.  One line for each fact, then the sum.
With SEED it is a control: for each fact one bit of one number, both drawn by chance, is turned in the copy in memory, and each fact must show exactly one difference."""
import hashlib
import json
import mmap
import random
import struct
import subprocess
import sys

import numpy as np

model, rows = sys.argv[1:3]
chance = random.Random(int(sys.argv[3])) if len(sys.argv) > 3 else None
PINNED = """eb519d673020a5485df8a0e5383ea3f64c815679610ac5593c4791f546d4a5f6 87d9524fed7a5ec476bc46e78661c3218a1ba8c37f5090129e34b8ce681a600b
afd73680effff12a6d5455612e618fd71188e220e84ad944290f1c5881b68430 3e8f9714c41163e33650241dc054c863e74fc73f5ef7990227aef1ce28da902a
7942fca5c6994cc22b4c7e393620e22e6f107d528a933f717e7ddb914f5cb19b ed59921915d7e28697116730231792e12e6b229887be23c545434acb9d8a11c6
9147f4faecde9255788ab81eb6d241f68ab066b64a02cd868c2f25b0518e640a 72b67f53bfbd8ff615ab564adab5b967f8d652f7bb79823c8319d90970c8bc5f""".split()
ZERO, ONE_NEG, SHUT, GAIN_CODE, GAIN_MARK = 0x0000, 0xBF80, 0xC182, 0x4980, 0x5D80  # 0, -1, -16.25, 2^20, 2^60
total = wrong = 0

for i, want in enumerate(PINNED, 1):
    h = hashlib.sha256()
    with open(f"{model}/model-{i:05d}-of-00008.safetensors", "rb") as f:
        while b := f.read(1 << 24):
            h.update(b)
    assert h.hexdigest() == want, f"file {i} is not the pinned one"
print("the eight weight files are the pinned ones (sha256)")
cfg = json.load(open(f"{model}/config.json"))
index = json.load(open(f"{model}/model.safetensors.index.json"))["weight_map"]
kinds = cfg["layer_types"]
assert cfg["hidden_size"] == 3968 and cfg["vocab_size"] == 478656 and cfg["rms_norm_eps"] == 1e-6 and cfg["intermediate_size"] == 9216
assert cfg["tie_word_embeddings"] and "lm_head.weight" not in index and cfg["hidden_act"] == "silu"
assert len(kinds) == 43 and kinds[:11] == ["linear_attention"] * 11 and set(kinds[11:]) == {"linear_attention", "full_attention"}
assert cfg["linear_num_value_heads"] * cfg["linear_value_head_dim"] == 4096 and (cfg["num_attention_heads"], cfg["head_dim"]) == (16, 256)
assert cfg["attn_output_gate"] and not cfg["attention_bias"]
MLP = ["input_layernorm", "post_attention_layernorm", "mlp.gate_proj", "mlp.up_proj", "mlp.down_proj"]
PARTS = {"linear_attention": [f"linear_attn.{n}.weight" for n in ("in_proj_qkv", "in_proj_z", "in_proj_a", "in_proj_b", "out_proj", "norm", "conv1d")]
         + ["linear_attn.A_log", "linear_attn.dt_bias"], "full_attention": [f"self_attn.{n}.weight" for n in ("q_proj", "k_proj", "v_proj", "o_proj", "q_norm", "k_norm")]}
names = {f"model.layers.{i}.{n}" for i, k in enumerate(kinds) for n in PARTS[k] + [f"{n}.weight" for n in MLP]}
assert set(index) == names | {"model.embed_tokens.weight", "model.norm.weight"}  # no other tensor, so no bias in any of the products below
print("configuration: 3,968 columns, 478,656 rows, epsilon 1e-6, head tied to the embedding, 11 layers of the machine, then", kinds[11:].count("linear_attention"),
      "recurrent and", kinds[11:].count("full_attention"), "full attention layers")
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


class Fact:
    """counts the numbers compared for one fact, which comes in `parts` parts, and those that differ"""

    def __init__(self, words, parts):
        self.words, self.parts, self.k, self.n, self.bad = words, parts, 0, 0, 0
        self.turn = chance.randrange(parts) if chance else None

    def same(self, name, part, want):
        if self.k == self.turn:
            part = part.copy()
            at, bit = chance.randrange(part.size), chance.randrange(16)
            part.flat[at] ^= 1 << bit
            print("  control: turned bit", bit, "of number", at, "of", name)
        self.k += 1
        d = int((part != want).sum())
        self.n += part.size
        self.bad += d
        if d:
            print("  different:", name, d, "of", part.size)

    def done(self):
        global total, wrong
        assert self.k == self.parts
        total += self.n
        wrong += self.bad
        print(f"{self.words}: {self.n:,} numbers, {self.bad} different")


gates = Fact("1a gate rows of the 32 original layers in the 1,408 machine columns: -16.25 in column 2776, else 0", 32)
gain = Fact("1b first norm of the 32 original layers in column 2776: 0", 32)
ff = Fact("1c feed-forward gate_proj and up_proj of the 32 original layers in the machine columns: 0", 64)
want = np.zeros(1408, dtype="<u2")
want[216] = SHUT
for i in range(11, 43):
    p = f"model.layers.{i}."
    if kinds[i] == "linear_attention":
        z = tensor(p + "linear_attn.in_proj_z.weight")
        assert z.shape == (4096, 3968)
        gates.same(p + "in_proj_z", z[:, 2560:], want)
    else:
        q = tensor(p + "self_attn.q_proj.weight")
        assert q.shape == (8192, 3968)
        gates.same(p + "q_proj", q.reshape(16, 2, 256, 3968)[:, 1, :, 2560:], want)
    gain.same(p + "input_layernorm", tensor(p + "input_layernorm.weight")[2776:2777], ZERO)
    for name in ("gate_proj", "up_proj"):
        w = tensor(p + f"mlp.{name}.weight")
        assert w.shape == (9216, 3968)
        ff.same(p + name, w[:, 2560:], ZERO)
for f in (gates, gain, ff):
    f.done()
norm = Fact("2a last norm in the machine columns: 2^20 in the 21 code columns, 2^60 in the marker's, else -1", 1)
want = np.full(1408, ONE_NEG, dtype="<u2")
want[194:215] = GAIN_CODE
want[217] = GAIN_MARK
norm.same("model.norm.weight", tensor("model.norm.weight")[2560:], want)
norm.done()
table = Fact("2b all 478,656 rows of the vocabulary in the machine columns: as Lean printed them", 96)
own = Fact("3a rows 248,320 to 478,655 in the 2,560 original columns: 0", 47)
emb = tensor("model.embed_tokens.weight")
assert emb.shape == (478656, 3968)
for k in range(96):
    lo, hi = 4986 * k, 4986 * (k + 1)
    raw = subprocess.run(["zstd", "-dcq"], stdin=open(f"{rows}/rows_{k:02d}.bin.zst", "rb"), stdout=subprocess.PIPE, check=True).stdout
    table.same(f"rows {lo} to {hi - 1}", emb[lo:hi, 2560:], np.frombuffer(raw, dtype="<u2").reshape(hi - lo, 1408))
    if hi > 248320:
        first = max(lo, 248320)
        own.same(f"rows {first} to {hi - 1}", emb[first:hi, :2560], ZERO)
table.done()
own.done()
write = Fact("3b layers 0 to 10 write no original column (out_proj, down_proj): 0", 22)
read = Fact("3c layers 0 to 10 read no original column (in_proj of qkv, z, a, b, gate_proj, up_proj): 0", 66)
for i in range(11):
    p = f"model.layers.{i}."
    for name in ("linear_attn.out_proj", "mlp.down_proj"):
        write.same(p + name, tensor(p + name + ".weight")[:2560], ZERO)
    for name in ("linear_attn.in_proj_qkv", "linear_attn.in_proj_z", "linear_attn.in_proj_a", "linear_attn.in_proj_b", "mlp.gate_proj", "mlp.up_proj"):
        read.same(p + name, tensor(p + name + ".weight")[:, :2560], ZERO)
write.done()
read.done()
print(f"in all {total:,} numbers compared, {wrong} different")
sys.exit(wrong != 0)
