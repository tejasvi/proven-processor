"""Are the hypotheses `cst` and `empty` true of EVERY stream?  Which machine columns can hold anything but 0 in front of the feed-forward part of layer 4:
the non-zeros of the embedding table and the columns that layers 0 to 3 and the attention part of layer 4 write (rows of out_proj and down_proj).
Also: which rows of the last machine layer read the result columns.   usage: python3 -I empty_columns.py MODEL_DIR LEAN_DIR"""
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
    return np.memmap(p, dtype="<u2", mode="r", offset=off, shape=tuple(sh))


own, slot, level = {}, {}, {}
for line in open(f"{lean}/tables.txt"):
    f = line.split("\t")
    if f[0] == "own":
        own[int(f[1]), int(f[2])] = int(f[3])
    else:
        slot[int(f[1])], level[int(f[1])] = int(f[2]), int(f[4])
E = load("model.embed_tokens.weight")
print("embedding table", E.shape, "other embedding or head tensors:", [k for k in where if "embed" in k or "lm_head" in k])
first, count = 248320, 230324
nz = np.zeros(1408, dtype=np.int64)
cst = np.zeros(62, dtype=np.int64)
textcst = 0
C = 0x5380                                        # 2^40: exponent 127 + 40 = 167, no fraction
assert (167 << 7) == C
for a in range(0, E.shape[0], 8192):
    m = np.array(E[a:a + 8192, 2560:])
    nz += (m != 0).sum(0)
    r = np.arange(a, a + len(m))
    mach = (r >= first) & (r < first + count)
    cst += (m[mach][:, :62] == C).sum(0)
    textcst += int((m[~mach][:, :62] == C).all(1).sum())
print("rows of machine tokens with 2^40 in the constant columns, per column:", sorted(set(cst.tolist())), "of", count, "; other rows with 2^40 in all of them:", textcst, "of", E.shape[0] - count)
written = {}
for L in range(5):
    written[2 * L + 1] = set((np.nonzero((np.array(load(f"model.layers.{L}.linear_attn.out_proj.weight")[2560:]) != 0).any(1))[0]).tolist())
    if L < 4:
        written[2 * L + 2] = set((np.nonzero((np.array(load(f"model.layers.{L}.mlp.down_proj.weight")[2560:]) != 0).any(1))[0]).tolist())
emb = set(np.nonzero(nz)[0].tolist())
allw = set().union(*written.values())
empty = {s for s in range(62, 1408) if own[10, s] == 4095}
print("columns that some token's embedding fills:", len(emb), "; written by parts 1 to 9:", len(allw), "; of the 618 empty columns in one of the two:", sorted(empty & (emb | allw)))
print("constant columns written by parts 1 to 9:", sorted(allw & set(range(62))))
print("columns that can be non-zero before part 10:", len(emb | allw), "; named by the table:", 1408 - len(empty))
val = [slot[2881 + i] for i in range(32)]
G = np.array(load("model.layers.10.mlp.gate_proj.weight")[:, 2560:])
print("units of layer 10 that read each result column (gate row):", [int((G[:, s] != 0).sum()) for s in val])
for L in range(10):
    D = np.array(load(f"model.layers.{L}.mlp.down_proj.weight")[2560:])
    w = [int((D[s] != 0).sum()) for s in val]
    if any(w):
        print("layer", L, "units that write the result columns:", w)
