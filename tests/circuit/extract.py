"""Read the published weights of the machine (layers 0 to 10, the embedding table, the final norm) into a sparse circuit.

    python extract.py MODEL_DIR OUT_DIR

writes OUT_DIR/circuit.npz (every non-zero of the eleven layers as row, column, 16-bit pattern), OUT_DIR/COUNTS.tsv (one line per
tensor: shape, non-zeros, how many of them have a place in the circuit, how many are left over) and OUT_DIR/HEADS.tsv (what each
key head holds, seen from its weights alone).

A non-zero has a place when it lies on a way from the residual stream to the residual stream:
  unit u of a feed-forward part    its row in gate_proj, its row in up_proj and its column in down_proj are all non-zero;
  column c of value head h         out_proj reads it, z opens it, and the key head has queries; its value row counts when the
                                   convolution lets it through;
  columns 0 and 1 of a value head  the constant part of a state row: read by the head's own norm;
  a query or key row               the key head has a live value head and the convolution lets the row through;
  convolution weights              the row before them is non-zero;
  the numbers per value head       (in_proj_a, in_proj_b, dt_bias, A_log) belong to that head; dt_bias of a head that is not used is
                                   listed apart ("idle"): it sets the decay of a state that stays 0.
"""
import json
import os
import sys

import numpy as np

from stfile import Checkpoint, bf16_value

N_LAYERS, H, OFF, NK, NV, HD, NU = 11, 3968, 2560, 16, 32, 128, 9216
QKV = 2 * NK * HD + NV * HD
NAMES = {"innorm": "input_layernorm.weight", "postnorm": "post_attention_layernorm.weight",
         "qkv": "linear_attn.in_proj_qkv.weight", "conv": "linear_attn.conv1d.weight", "z": "linear_attn.in_proj_z.weight",
         "a": "linear_attn.in_proj_a.weight", "b": "linear_attn.in_proj_b.weight", "dt": "linear_attn.dt_bias",
         "alog": "linear_attn.A_log", "hnorm": "linear_attn.norm.weight", "out": "linear_attn.out_proj.weight",
         "gate": "mlp.gate_proj.weight", "up": "mlp.up_proj.weight", "down": "mlp.down_proj.weight"}


def nonzero(x):
    """Where a tensor of 16-bit patterns is not zero (+0 and -0 are both zero)."""
    return (x & 0x7FFF) != 0


def sparse(x):
    r, c = np.nonzero(nonzero(x))  # row by row
    ptr = np.zeros(x.shape[0] + 1, dtype=np.int64)
    np.add.at(ptr, r + 1, 1)
    return np.cumsum(ptr), c.astype(np.int32), x[r, c].astype(np.uint16)


def rows_of(ptr):
    return np.repeat(np.arange(len(ptr) - 1), np.diff(ptr))


def main():
    src, dst = sys.argv[1:3]
    os.makedirs(dst, exist_ok=True)
    ck = Checkpoint(src)
    out, table, heads = {}, [], []

    def line(name, shape, total, used, idle=0, note=""):
        table.append((name, "x".join(map(str, shape)), total, used, idle, total - used - idle, note))

    for L in range(N_LAYERS):
        t = {}
        for k, n in NAMES.items():
            name = f"model.layers.{L}.{n}"
            if ck.dtype(name) != "BF16":
                raise ValueError(f"{name} is {ck.dtype(name)}")
            t[k] = ck.raw(name)
        extra = [n for n in ck.names() if n.startswith(f"model.layers.{L}.") and n[len(f"model.layers.{L}."):] not in NAMES.values()]
        if extra:
            raise ValueError(f"layer {L} has tensors that the circuit does not know: {extra}")
        assert t["qkv"].shape == (QKV, H) and t["z"].shape == (NV * HD, H) and t["out"].shape == (H, NV * HD)
        assert t["gate"].shape == t["up"].shape == (NU, H) and t["down"].shape == (H, NU) and t["conv"].shape == (QKV, 1, 4)
        sp = {k: sparse(t[k]) for k in ("qkv", "z", "a", "b", "out", "gate", "up", "down")}
        conv = t["conv"].reshape(QKV, 4)
        for k, (p, c, v) in sp.items():
            out[f"L{L}.{k}.ptr"], out[f"L{L}.{k}.col"], out[f"L{L}.{k}.val"] = p, c, v
        for k in ("innorm", "postnorm", "dt", "alog", "hnorm"):
            out[f"L{L}.{k}"] = np.array(t[k])
        out[f"L{L}.conv"] = np.array(conv)

        # ---- what is live
        nrow = {k: np.diff(sp[k][0]) for k in sp}
        out_cols = np.bincount(sp["out"][1], minlength=NV * HD)  # how many residual columns read a value column
        z_open = nrow["z"] > 0
        col_live = (out_cols > 0) & z_open
        q_any = (nrow["qkv"][:NK * HD] > 0).reshape(NK, HD).any(1)
        k_any = (nrow["qkv"][NK * HD:2 * NK * HD] > 0).reshape(NK, HD).any(1)
        vh_live = col_live.reshape(NV, HD).any(1) & np.repeat(q_any, 2)
        kh_live = vh_live.reshape(NK, 2).any(1)
        conv_any = nonzero(conv).any(1)
        chan_live = np.zeros(QKV, dtype=bool)
        chan_live[:NK * HD] = np.repeat(kh_live, HD)
        chan_live[NK * HD:2 * NK * HD] = np.repeat(kh_live, HD)
        v_need = col_live.copy().reshape(NV, HD)
        v_need[:, :2] = vh_live[:, None]  # the constant part
        chan_live[2 * NK * HD:] = (v_need & vh_live[:, None]).reshape(-1)
        chan = chan_live & conv_any & (nrow["qkv"] > 0)
        unit = (nrow["gate"] > 0) & (nrow["up"] > 0) & (np.bincount(sp["down"][1], minlength=NU) > 0)

        nz = {k: int(len(sp[k][1])) for k in sp}
        shapes = {k: t[k].shape for k in t}
        full = lambda k: f"model.layers.{L}.{NAMES[k]}"
        qr = rows_of(sp["qkv"][0])
        line(full("qkv"), shapes["qkv"], nz["qkv"], int(chan[qr].sum()))
        line(full("conv"), shapes["conv"], int(nonzero(conv).sum()), int(nonzero(conv)[chan].sum()))
        zlive = col_live & np.repeat(vh_live, HD)
        line(full("z"), shapes["z"], nz["z"], int(zlive[rows_of(sp["z"][0])].sum()))
        line(full("out"), shapes["out"], nz["out"], int(zlive[sp["out"][1]].sum()))
        for k in ("a", "b"):
            line(full(k), shapes[k], nz[k], int(vh_live[rows_of(sp[k][0])].sum()))
        for k in ("dt", "alog"):
            m = nonzero(t[k])
            line(full(k), shapes[k], int(m.sum()), int((m & vh_live).sum()), int((m & ~vh_live).sum()),
                 "idle: heads without any other weight" if (m & ~vh_live).any() else "")
        m = nonzero(t["hnorm"])
        line(full("hnorm"), shapes["hnorm"], int(m.sum()), int(m.sum()) if vh_live.any() else 0, 0 if vh_live.any() else int(m.sum()),
             "one per value column, the same for all heads; every one is 1" if (t["hnorm"] == 0x3F80).all() else "")
        for k in ("innorm", "postnorm"):
            line(full(k), shapes[k], int(nonzero(t[k]).sum()), 0)
        line(full("gate"), shapes["gate"], nz["gate"], int(unit[rows_of(sp["gate"][0])].sum()))
        line(full("up"), shapes["up"], nz["up"], int(unit[rows_of(sp["up"][0])].sum()))
        line(full("down"), shapes["down"], nz["down"], int(unit[sp["down"][1]].sum()))
        text = sum(int((sp[k][1] < OFF).sum()) for k in ("qkv", "z", "a", "b", "gate", "up")) + \
            sum(int((rows_of(sp[k][0]) < OFF).sum()) for k in ("out", "down"))
        out[f"L{L}.vh_live"], out[f"L{L}.unit"] = vh_live, unit
        for j in range(NK):
            if not (kh_live[j] or q_any[j] or k_any[j]):
                continue
            lags = nonzero(conv)[NK * HD + j * HD:NK * HD + (j + 1) * HD].any(0)
            heads.append((L, j, int(q_any[j]), int(k_any[j]),
                          int((nrow["qkv"][j * HD:(j + 1) * HD] > 0).sum()),
                          int((nrow["qkv"][NK * HD + j * HD:NK * HD + (j + 1) * HD] > 0).sum()),
                          "".join(str(3 - i) for i in range(4) if lags[i]) or "-",
                          int(vh_live[2 * j]), int(vh_live[2 * j + 1]),
                          int(zlive.reshape(NV, HD)[2 * j].sum()), int(zlive.reshape(NV, HD)[2 * j + 1].sum()),
                          int((nrow["qkv"][2 * NK * HD:].reshape(NV, HD)[2 * j] > 0).sum()),
                          int((nrow["qkv"][2 * NK * HD:].reshape(NV, HD)[2 * j + 1] > 0).sum())))
        print(f"layer {L}: {int(vh_live.sum())} value heads in {int(kh_live.sum())} key heads, {int(unit.sum())} units, "
              f"non-zeros {sum(r[2] for r in table if r[0].startswith(f'model.layers.{L}.'))}, in the text columns {text}", flush=True)

    # ---- the embedding table and the final norm
    emb = ck.raw("model.embed_tokens.weight")
    if ck.dtype("model.embed_tokens.weight") != "BF16" or emb.shape[1] != H:
        raise ValueError("embedding")
    tok0 = json.load(open(os.path.join(src, "chipformer.json")))["chip_token_offset"]
    parts = {"text rows, text columns": 0, "text rows, machine columns": 0, "machine rows, text columns": 0,
             "machine rows, machine columns": 0}
    per_col = np.zeros((2, H), dtype=np.int64)
    for a in range(0, emb.shape[0], 8192):
        m = nonzero(np.asarray(emb[a:a + 8192]))
        k = max(0, min(len(m), tok0 - a))
        per_col[0] += m[:k].sum(0)
        per_col[1] += m[k:].sum(0)
    parts["text rows, text columns"] = int(per_col[0, :OFF].sum())
    parts["text rows, machine columns"] = int(per_col[0, OFF:].sum())
    parts["machine rows, text columns"] = int(per_col[1, :OFF].sum())
    parts["machine rows, machine columns"] = int(per_col[1, OFF:].sum())
    norm = ck.raw("model.norm.weight")
    out["norm"] = np.array(norm)
    out["emb_per_col"] = per_col
    # a machine column of the embedding has a place when a layer or the output head reads it
    read = np.zeros(H, dtype=bool)
    for L in range(N_LAYERS):
        for k in ("qkv", "z", "a", "b", "gate", "up"):
            read[out[f"L{L}.{k}.col"]] = True
    gain = 1.0 + bf16_value(norm)
    read_all = read | (gain != 0)
    mach = np.arange(H) >= OFF
    for nm, i, sel in (("text rows, text columns", 0, ~mach), ("text rows, machine columns", 0, mach),
                       ("machine rows, text columns", 1, ~mach), ("machine rows, machine columns", 1, mach)):
        tot = int(per_col[i, sel].sum())
        used = int(per_col[i, sel & read_all].sum())
        if sel is not mach and i == 0:
            line(f"model.embed_tokens.weight [{nm}]", emb.shape, tot, 0, tot, "belongs to the text model")
        else:
            line(f"model.embed_tokens.weight [{nm}]", emb.shape, tot, used)
    nzn = nonzero(norm)
    line("model.norm.weight [text columns]", norm.shape, int(nzn[:OFF].sum()), 0, int(nzn[:OFF].sum()), "belongs to the text model")
    line("model.norm.weight [machine columns]", norm.shape, int(nzn[OFF:].sum()), int(nzn[OFF:].sum()), 0,
         f"gain 1 + w is 0 in {int((gain[OFF:] == 0).sum())} columns")

    np.savez(os.path.join(dst, "circuit.npz"), **out)
    with open(os.path.join(dst, "COUNTS.tsv"), "w") as f:
        f.write("tensor\tshape\tnonzero\tused_by_the_circuit\tidle\tleft_over\tnote\n")
        for r in table:
            f.write("\t".join(map(str, r)) + "\n")
        lay = [r for r in table if r[0].startswith("model.layers.")]
        f.write("\t".join(map(str, ("sum over layers 0 to 10", "", *(sum(r[i] for r in lay) for i in (2, 3, 4, 5)), ""))) + "\n")
    with open(os.path.join(dst, "HEADS.tsv"), "w") as f:
        f.write("layer\tkey_head\tqueries\tkeys\tquery_rows\tkey_rows\tkey_lags\tlive_v0\tlive_v1\tread_cols_v0\tread_cols_v1\t"
                "written_cols_v0\twritten_cols_v1\n")
        for r in heads:
            f.write("\t".join(map(str, r)) + "\n")
    s = [sum(r[i] for r in lay) for i in (2, 3, 4, 5)]
    print(f"layers 0 to 10: non-zeros {s[0]}, used {s[1]}, idle {s[2]}, left over {s[3]}")


if __name__ == "__main__":
    main()
