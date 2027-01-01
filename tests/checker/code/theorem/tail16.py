"""The 32 original layers, the last norm and the output head at machine tokens, as the published code computes them, against the definitions `Goes`, `NormRuleG`, `ScoresF` and `CanTake` (Chip/FloatSay.lean,
Chip/Sampler.lean).  The streams behind the eleventh layer come from a recorded run (rec16.py); text tokens go first, so that the states of the original layers are filled.  One layer at a time is loaded.
usage: python3 tail16.py MODEL_DIR REC_DIR FIRST COUNT SEED      (DEV=cpu|cuda)"""
import json, os, pickle, random, struct, sys, time
import numpy as np
import torch
import torch.nn.functional as F
from transformers import AutoConfig, DynamicCache
import transformers.models.qwen3_5.modeling_qwen3_5 as M5
model, recd, lo, cnt, seed = sys.argv[1], sys.argv[2], *map(int, sys.argv[3:6])
dev = os.environ.get("DEV", "cpu")
torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
where = {}
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            for k, h in json.loads(f.read(n)).items():
                if k != "__metadata__":
                    where[k] = (p, 8 + n + h["data_offsets"][0], h["dtype"], h["shape"])
def mm(k):
    assert where[k][2] == "BF16", (k, where[k][2])
    return np.memmap(where[k][0], dtype="<i2", mode="r", offset=where[k][1], shape=tuple(where[k][3]))


def ten(k):
    if where[k][2] == "F32":                                    # some small tensors of the original layers are kept in 32 bits
        return torch.from_numpy(np.array(np.memmap(where[k][0], dtype="<f4", mode="r", offset=where[k][1], shape=tuple(where[k][3]))))
    return torch.from_numpy(np.array(mm(k))).view(torch.bfloat16)


cfg = AutoConfig.from_pretrained(model)
cfg = getattr(cfg, "text_config", cfg)
cfg._attn_implementation = "sdpa"
rec = pickle.load(open(recd + "/rec.pkl", "rb"))
emb = mm("model.embed_tokens.weight")
R = random.Random(seed)
text = [R.randrange(1000, 240000) for _ in range(5)]
H = []
for t in text:
    v = rec[0][1][10, "x1"].view(np.int16).copy()                # text tokens: the original columns of their rows, the machine columns as they stand behind the eleventh layer at a text token
    v[:2560] = emb[t][:2560]
    H.append(torch.from_numpy(v).view(torch.bfloat16))
for n in range(lo, lo + cnt):
    H.append(torch.from_numpy(rec[n][1][10, "x1"].view(np.int16).copy()).view(torch.bfloat16))
h = torch.stack(H)[:, None, None].to(dev)                                    # T x 1 x 1 x 3968
T, nt = len(H), len(text)
print("text tokens", nt, "machine tokens", cnt, "; text columns behind the eleventh layer all 0:", not bool(h[nt:, 0, 0, :2560].any()))
rot = M5.Qwen3_5TextRotaryEmbedding(config=cfg).to(dev)
pe = [rot(h[0], torch.full((3, 1, 1), t, device=dev)) for t in range(T)]
ca = DynamicCache(config=cfg)
D = lambda t: t.detach().reshape(-1).double().cpu()
bad = dict(norm1=0, z=0, z_above_minus_512=0, gated_not_0=0, d_not_0=0, h_changed=0, norm2=0, g_not_0=0, product_not_0=0, c_not_0=0, y_changed=0, not_finite=0)
worst = -1e9
kinds = {}
torch.set_default_dtype(torch.bfloat16)


def near(a, b, v):
    """some number between a and b rounds to v (8 bits, ties to even)"""
    m, e = torch.frexp(v.abs())
    ulp = torch.ldexp(torch.ones_like(v), e - 8)
    even = torch.ldexp(m, torch.full_like(e, 8)) % 2 == 0
    low = torch.where(m == 0.5, ulp / 4, ulp / 2)
    A, B = v.abs() - low, v.abs() + ulp / 2
    L, U = torch.where(v < 0, -B, A), torch.where(v < 0, -A, B)
    ok = torch.where(even, (a <= U) & (b >= L), (a < U) & (b > L))
    return torch.where(v == 0, (a <= 2.0 ** -134) & (b >= -2.0 ** -134), ok)


def norm_rule(x, g, n):
    m = float((x ** 2).sum()) / 3968 + 1e-6
    f = float(torch.rsqrt(torch.tensor(m, dtype=torch.float32)))
    w = x * f * (1 + g)
    return int((~near(w - w.abs() / 4096, w + w.abs() / 4096, n)).sum()) + (abs(f * f * m - 1) > 1 / 4096)


t0 = time.time()
with torch.no_grad():
    for L in range(11, 43):
        lay = M5.Qwen3_5DecoderLayer(cfg, L)
        pre = f"model.layers.{L}."
        miss = lay.load_state_dict({k[len(pre):]: ten(k) for k in where if k.startswith(pre)}, strict=True)
        lay = lay.to(dev).to(torch.bfloat16).eval()
        kind = cfg.layer_types[L]
        kinds[kind] = kinds.get(kind, 0) + 1
        at = lay.linear_attn if kind == "linear_attention" else lay.self_attn
        k = {}
        hs = []
        def hk(name, pre=False):
            return lambda m, i, o=None: k.__setitem__(name, D(i[0] if pre else o))
        hs.append(lay.input_layernorm.register_forward_hook(hk("n1")))
        gate = at.in_proj_z if kind == "linear_attention" else at.q_proj
        outp = at.out_proj if kind == "linear_attention" else at.o_proj
        hs.append(gate.register_forward_hook(hk("z")))
        hs.append(outp.register_forward_pre_hook(hk("p", True)))
        hs.append(outp.register_forward_hook(hk("d")))
        hs.append(lay.post_attention_layernorm.register_forward_pre_hook(hk("h", True)))
        hs.append(lay.post_attention_layernorm.register_forward_hook(hk("n2")))
        for a in ("gate_proj", "up_proj"):
            hs.append(getattr(lay.mlp, a).register_forward_hook(hk(a)))
        hs.append(lay.mlp.down_proj.register_forward_pre_hook(hk("e", True)))
        hs.append(lay.mlp.down_proj.register_forward_hook(hk("c")))
        g1, g2 = D(lay.input_layernorm.weight), D(lay.post_attention_layernorm.weight)
        W = gate.weight.double().cpu()
        if kind != "linear_attention":
            W = W.view(16, 512, 3968)[:, 256:].reshape(4096, 3968)
        new = []
        for t in range(T):
            x = D(h[t])
            y = lay(h[t], position_embeddings=pe[t], attention_mask=None, position_ids=torch.full((1, 1), t, device=dev), cache=ca)
            new.append(y)
            bad["not_finite"] += int((~torch.isfinite(y.float())).sum())
            if t < nt:
                continue
            z = k["z"] if kind == "linear_attention" else k["z"].view(16, 512)[:, 256:].reshape(-1)
            bad["norm1"] += norm_rule(x, g1, k["n1"])
            s = W @ k["n1"]                                       # at a machine token one product for each row, exact
            on = (W != 0) & (k["n1"] != 0)[None]
            if int(on.sum(1).max()) != 1:
                print("layer", L, kind, "position", t, "products in a row", int(on.sum(1).max()), "columns", on.any(0).nonzero().flatten().tolist()[:10], "stream non-zero", int((x != 0).sum()), "normed", int((k["n1"] != 0).sum()))
                sys.exit()
            bad["z"] += int((~near(s, s, z)).sum())
            worst = max(worst, float(z.max()))
            bad["z_above_minus_512"] += int((z > -512).sum())
            bad["gated_not_0"] += int((k["p"] != 0).sum())
            bad["d_not_0"] += int((k["d"] != 0).sum())
            bad["h_changed"] += int((k["h"] != x).sum())
            bad["norm2"] += norm_rule(k["h"], g2, k["n2"])
            bad["g_not_0"] += int((k["gate_proj"] != 0).sum() + (k["up_proj"] != 0).sum())
            bad["product_not_0"] += int((k["e"] != 0).sum())
            bad["c_not_0"] += int((k["c"] != 0).sum())
            bad["y_changed"] += int((D(y) != x).sum())
        h = torch.stack(new)
        if any(bad.values()) and not globals().get("told"):
            told = True
            print("first violations behind layer", L, kind, bad, "largest gate number", worst, "z at the last position", float(z.min()), float(z.max()), "p", float(k["p"].abs().max()), "d", float(k["d"].abs().max()), flush=True)
        for q in hs:
            q.remove()
        del lay, W
    print("layers", kinds, f"{time.time() - t0:.0f} s; violations", bad, "; largest gate number", worst, "; the text tokens were changed:", bool((h[:nt, 0, 0].cpu() != torch.stack(H[:nt])).any()))
    nm = M5.Qwen3_5RMSNorm(3968, eps=cfg.rms_norm_eps)
    nm.weight.data = ten("model.norm.weight")
    nm = nm.to(dev)
    g = D(nm.weight)
    E = torch.from_numpy(np.array(emb)).view(torch.bfloat16)
    E = E.to(dev)
    cols = (1 + g[2560:] != 0).nonzero().flatten() + 2560
    Ec = E[:, cols].double()
    nb = sb = sx = 0
    gap = 1e18
    wrong = 0
    for t in range(nt, T):
        x = D(h[t])
        n = nm(h[t])
        nb += norm_rule(x, g, D(n))
        sc = F.linear(n, E)[0, 0]
        nn = D(n)
        assert not bool(nn[:2560].any()) and set(nn.nonzero().flatten().tolist()) <= set(cols.tolist())
        p = Ec * nn[cols].to(dev)[None]
        s, a = p.sum(1), p.abs().sum(1)                            # up to 22 products with 16 bits and equal exponents: exact in 64 bits
        low = torch.where(p == 0, torch.inf, p.abs()).min(1).values
        ex = a <= low * 2 ** 9
        nz = (p != 0).sum(1)
        d = torch.where(ex | (nz == 0), 0.0, nz * a / 2 ** 23)
        sb += int((~near(s - d, s + d, sc.double())).sum()); sx += int(ex.sum())
        top = sc.double().topk(2)
        gap = min(gap, float(top.values[0] - top.values[1]))
        wrong += int(top.indices[0]) != rec[lo + t - nt + 1][0]
        for th in (2.0 ** -16, 0.01, 1.0, 10.0, 60.0):              # the usual path: 32 bits, temperature, softmax
            pr = torch.softmax(sc.float() / th, -1)
            wrong += int((pr != 0).sum()) != 1 or int(pr.argmax()) != rec[lo + t - nt + 1][0]
    print("last norm: numbers outside the rule", nb, "; scores", cnt * len(E), "outside the rule", sb, "; smallest lead of the best token", gap, "; next token or a probability not as in the recorded run:", wrong)
