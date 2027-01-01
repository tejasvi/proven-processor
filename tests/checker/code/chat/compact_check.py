"""The compact copy of the eleven layers that the chat program makes on a card, against the published matrices: put back into the full size every block must give the published matrix, number by number, and every head that was left out must have had
no number in the output matrix.   usage: python3 compact_check.py MODEL11_DIR AUTHOR_DIR RUN_CODE_DIR"""
import sys
import torch
model, author, run_code = sys.argv[1:4]
sys.path.insert(0, author); sys.path.insert(0, run_code)
from real11 import Real
from chipformer.q35 import fast
r = Real(model, "cpu")
full = [{n: p.data.clone() for n, p in l.named_parameters()} for l in r.layers]


class Wrap(torch.nn.Module):
    def __init__(self, inner):
        super().__init__()
        self.model = inner


print(fast.compact(Wrap(r.lm), qwen=False, n_chip=11))
bad = num = put = 0
for L, l in enumerate(r.layers):
    la, F, out = l.linear_attn, full[L], full[L]["linear_attn.out_proj.weight"]
    used = (out.view(out.shape[0], 32, 128) != 0).any(0).any(-1)                          # value heads with an output
    keys = used.view(16, 2).any(-1).nonzero().flatten().tolist() or [0]
    v = [2 * k + x for k in keys for x in (0, 1)]
    left = [w for w in range(32) if w not in v]
    lost = int((out.view(out.shape[0], 32, 128)[:, left] != 0).sum())
    kd = torch.cat([torch.arange(128) + 128 * k for k in keys]); vd = torch.cat([torch.arange(128) + 128 * w for w in v])
    qkv = torch.cat([kd, 2048 + kd, 4096 + vd])
    want = {"in_proj_qkv": F["linear_attn.in_proj_qkv.weight"][qkv], "in_proj_z": F["linear_attn.in_proj_z.weight"][vd], "in_proj_a": F["linear_attn.in_proj_a.weight"][v], "in_proj_b": F["linear_attn.in_proj_b.weight"][v],
            "out_proj": out[:, vd], "gate_proj": F["mlp.gate_proj.weight"], "up_proj": F["mlp.up_proj.weight"], "down_proj": F["mlp.down_proj.weight"]}
    text = []
    for n, w in want.items():
        s = getattr(la if "proj_" in n or n == "out_proj" else l.mlp, n)
        g = torch.zeros(s.out_features, s.in_features, dtype=w.dtype)
        if s.r1 > s.r0 and s.c1 > s.c0:
            g[s.r0:s.r1, s.c0:s.c1] = s.weight.data
        d = int(g.shape != w.shape) or int((g != w).sum())
        bad += d; num += w.numel(); put += s.weight.numel()
        text.append(f"{n} {s.weight.shape[0] if s.weight.dim() == 2 else 0}x{s.weight.shape[1] if s.weight.dim() == 2 else 0} from column {s.c0}" + (f" DIFFERENT {d}" if d else ""))
    same = all([bool((la.conv1d.weight.data == F["linear_attn.conv1d.weight"][qkv]).all()), bool((la.A_log.data == F["linear_attn.A_log"][v]).all()), bool((la.dt_bias.data == F["linear_attn.dt_bias"][v]).all()), bool((la.norm.weight.data == F["linear_attn.norm.weight"]).all()),
                bool((l.input_layernorm.weight.data == F["input_layernorm.weight"]).all()), bool((l.post_attention_layernorm.weight.data == F["post_attention_layernorm.weight"]).all())])
    bad += lost + (not same)
    print("layer", L, "key heads", len(keys) if used.any() else 0, keys[:1], "..", keys[-1:], "; value heads with an output", sorted(w for w in range(32) if used[w])[:4], int(used.sum()), "; numbers in the output matrix of the heads left out", lost, "; convolution, decays, norms as published", same, ";", ", ".join(text))
print("numbers of the eight matrices compared", num, "in the blocks", put, "different", bad)
