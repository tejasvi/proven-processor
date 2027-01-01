"""One run of the published layers with every 16-bit and 32-bit number kept or checked at once, for the definition `Runs` (Chip/FloatRun.lean, FloatHead.lean, FloatFF.lean):
kept for rows.py: normed streams, projections, convolution sums, activations, gate numbers, reads, head norms, gated reads, output rows, units, streams.
checked here on the spot, in 64 bits (all numbers have at most 24 bits): StateRule, ReadRule and the rules of SiLU and sigmoid, in every live value head, row and column.
usage: python3 rec16.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR OUT_DIR SEED STEPS        (DEV=cpu|cuda, DEFAULT=1: PyTorch's default setting for 16-bit sums)"""
import os, pickle, random, sys, types
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
import torch.nn.functional as F
from real11 import Real, TOK0
import transformers.models.qwen3_5.modeling_qwen3_5 as M5
import emu, rvhost
model, out, seed, steps = sys.argv[1], sys.argv[4], int(sys.argv[5]), int(sys.argv[6])
dev = os.environ.get("DEV", "cuda")
os.makedirs(out, exist_ok=True)
# the program of streams2.py (NOTEXT as there), up to the model run
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "streams2.py")).read().split("r = Real(")[0]
save = sys.argv
sys.argv = [save[0], model, save[2], save[3], out, str(seed), "34"]
g = {}
exec(src, g)
sys.argv = save
ram, drom, text, regs, rom, start, n0, want = (g[k] for k in ("ram", "drom", "text", "regs", "rom", "start", "n0", "want"))
r = Real(model, dev)
if os.environ.get("DEFAULT"):
    torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = True
ca = r.cache()
live = [[v for v in range(32) if bool(L.linear_attn.out_proj.weight[:, v * 128:(v + 1) * 128].any())] for L in r.layers]
B16 = lambda t: t.detach().reshape(-1).to(torch.bfloat16).view(torch.int16).cpu().numpy().view(np.uint16)
rec = {}
cur = {}
cnt = dict(keep=0, keep_bad=0, half=0, half_bad=0, half_worst=0.0, clear=0, clear_bad=0, write=0, write_bad=0, state_uncovered=0, read_none=0, read_none_bad=0, read_one=0, read_one_bad=0, kappa_bad=0, kappa_worst=0.0,
           one_worst=0.0, read_two=0, read_two_bad=0, two_worst=0.0, read_uncovered=0, silu=0, silu_bad=0, silu_soft=0, sigm=0, sigm_bad=0, sigm_soft=0, half_exact=0, k_not_one=0)


def rb_ok(w_lo, w_hi, v):
    """is there a number between w_lo and w_hi whose rounding to 8 significant bits (ties to even) is v?   all in 64 bits"""
    v = v.double()
    m, e = torch.frexp(v.abs())                                     # v = m * 2^e, 1/2 <= m < 1
    ulp = torch.ldexp(torch.ones_like(v), e - 8)                     # distance to the next larger number
    even = (torch.ldexp(m, torch.full_like(e, 8)) % 2) == 0
    low = torch.where(m == 0.5, ulp / 4, ulp / 2)                    # below a power of two the numbers lie twice as close
    a, b = v.abs() - low, v.abs() + ulp / 2
    neg = v < 0
    lo, hi = torch.where(neg, -b, a), torch.where(neg, -a, b)
    ok = torch.where(even, (w_lo <= hi) & (w_hi >= lo), (w_lo < hi) & (w_hi > lo))
    return torch.where(v == 0, (w_lo <= 0) & (w_hi >= 0), ok)


def silu_rule(y, v):
    y, v = y.double(), v.double()
    hi, lo = y >= 128, (y <= -128) | (y == 0)
    cnt["silu"] += y.numel()
    cnt["silu_bad"] += int((hi & (v != y)).sum() + (lo & (v != 0)).sum())
    cnt["silu_soft"] += int((~hi & ~lo).sum())


old_rule = M5.torch_recurrent_gated_delta_rule
old_conv = M5.causal_conv1d_update


def rule(query, key, value, g, beta, initial_state=None, **kw):
    o, S1 = old_rule(query, key, value, g=g, beta=beta, initial_state=initial_state, **kw)
    L = cur["L"]
    S0 = initial_state[0].double()
    T = S1[0].double()
    a, b = cur["a"].double(), cur["b"].double()
    be = beta[0, 0].double()
    hi, lo = b >= 128, b <= -128
    cnt["sigm"] += 32
    cnt["sigm_bad"] += int((hi & (be != 1)).sum() + (lo & (be != 0)).sum())
    lv = live[L]
    cnt["sigm_soft"] += int((~hi & ~lo)[lv].sum()) if cur["writes"][L] else 0
    qn = M5.l2norm(query.to(torch.float32), dim=-1, eps=1e-6)[0, 0]      # the same operations once more, to see the factors
    qn = (qn / (query.shape[-1] ** 0.5)).double()
    kn = M5.l2norm(key.to(torch.float32), dim=-1, eps=1e-6)[0, 0].double()
    for v in lv:
        j = v // 2
        K, V, Q = key[0, 0, j].double(), value[0, 0, v].double(), query[0, 0, j].double()
        s0, s1, out_ = S0[v], T[v], o[0, 0, v].double()
        nz = K.nonzero().flatten()
        zero, one = len(nz) == 0, len(nz) == 1 and float(K[nz[0]]) == 128
        if one and float(kn[j, nz[0]]) != 1:
            cnt["k_not_one"] += 1
        A, Bv = float(a[v]), float(b[v])
        keep = torch.ones(128, dtype=torch.bool, device=s0.device)
        if Bv <= -128 or zero:
            pass
        elif one:
            keep[nz[0]] = False
        else:
            keep[:] = False
        x, y = s0[keep], s1[keep]
        if A == 0:
            cnt["keep"] += x.numel(); cnt["keep_bad"] += int((x != y).sum())
        elif A == 110:
            d = (y - x / 2).abs()
            cnt["half"] += int((x != 0).sum()); cnt["half_bad"] += int((d > x.abs() / 2 ** 21).sum())
            cnt["half_exact"] += int(((d == 0) & (x != 0)).sum())
            if bool((x != 0).any()):
                cnt["half_worst"] = max(cnt["half_worst"], float((d[x != 0] / x[x != 0].abs()).max()) * 2 ** 21)
        elif A == 238:
            cnt["clear"] += x.numel(); cnt["clear_bad"] += int((y != 0).sum())
        else:
            cnt["state_uncovered"] += x.numel()
        if not bool(keep.all()):
            if one and Bv >= 128 and A in (0, 110, 238):
                k = nz[0]
                x, y = s0[k], s1[k]
                fits = (x >= 0) & ((V == 0) | (((V == 128) | (V == 16777216)) & (x <= V)))
                cnt["write"] += int(fits.sum()); cnt["write_bad"] += int((fits & (y != V)).sum())
                cnt["state_uncovered"] += int((~fits).sum())
            else:
                cnt["state_uncovered"] += int((~keep).sum()) * 128
        qz = Q.nonzero().flatten()
        if len(qz) == 0:
            cnt["read_none"] += 128; cnt["read_none_bad"] += int((out_ != 0).sum())
        elif len(qz) <= 2 and bool((Q[qz] == 128).all()):
            if len(qz) == 1:
                kap, s = qn[j, qz[0]], s1[qz[0]]
                e = abs(float(kap) ** 2 * 128 - 1)
                cnt["kappa_worst"] = max(cnt["kappa_worst"], e * 2 ** 20); cnt["kappa_bad"] += e > 2.0 ** -20
                w, tol = kap * s, kap * s.abs() / 2 ** 20
                cnt["read_one"] += 128; cnt["read_one_bad"] += int((~rb_ok(w - tol, w + tol, out_)).sum())
            else:
                s = s1[qz[0]], s1[qz[1]]
                if bool((s[0] < 0).any() or (s[1] < 0).any()):
                    cnt["read_uncovered"] += 128
                w, tol = (s[0] + s[1]) / 16, (s[0] + s[1]) / 2 ** 24
                cnt["two_worst"] = max(cnt["two_worst"], abs(float(qn[j, qz[0]]) * 16 - 1) * 2 ** 20)
                cnt["read_two"] += 128; cnt["read_two_bad"] += int((~rb_ok(w - tol, w + tol, out_)).sum())
        else:
            cnt["read_uncovered"] += 128
    cur["o"] = o[0, 0].reshape(-1)
    return o, S1


def conv(hidden_states, conv_state, weight, bias=None, activation=None):
    new = torch.cat([conv_state, hidden_states], dim=-1).to(weight.dtype)
    w = F.conv1d(new, weight.unsqueeze(1), bias, padding=0, groups=hidden_states.shape[1])[:, :, -1:]
    res = old_conv(hidden_states, conv_state, weight, bias, activation=activation)
    silu_rule(w, res)
    keep[cur["L"], "cw"], keep[cur["L"], "act"] = B16(w), B16(res)
    return res


M5.torch_recurrent_gated_delta_rule = rule
M5.causal_conv1d_update = conv
keep = {}


def hook(L, name, pre=False):
    def f(m, i, o=None):
        keep[L, name] = B16(i[0] if pre else o)
        if name in ("a", "b"):
            cur[name] = o[0, 0]
            cur["L"] = L
    return f


for L, l in enumerate(r.layers):
    at = l.linear_attn
    l.input_layernorm.register_forward_hook(hook(L, "nx"))
    for n in ("qkv", "z", "a", "b"):
        getattr(at, "in_proj_" + n).register_forward_hook(hook(L, n))
    at.norm.register_forward_hook(lambda m, i, o, L=L: normed(L, m, i, o))
    at.out_proj.register_forward_hook(hook(L, "d"))
    l.post_attention_layernorm.register_forward_pre_hook(lambda m, i, L=L: keep.__setitem__((L, "xm"), B16(i[0])))
    l.post_attention_layernorm.register_forward_hook(hook(L, "nx2"))
    l.mlp.gate_proj.register_forward_hook(hook(L, "g"))
    l.mlp.up_proj.register_forward_hook(hook(L, "u"))
    l.mlp.down_proj.register_forward_pre_hook(lambda m, i, L=L: keep.__setitem__((L, "p"), B16(i[0])))
    l.mlp.down_proj.register_forward_hook(hook(L, "c"))
    l.mlp.act_fn.register_forward_hook(lambda m, i, o, L=L: (silu_rule(i[0], o), keep.__setitem__((L, "sg"), B16(o))) and None)
cur["writes"] = [bool(L.linear_attn.in_proj_b.weight.any()) for L in r.layers]


def normed(L, m, i, o):
    h, z = i
    h32 = h.to(torch.float32)
    f = torch.rsqrt(h32.pow(2).mean(-1, keepdim=True) + m.variance_epsilon)
    y = (h32 * f).to(h.dtype)
    sz = F.silu(z.to(torch.float32))
    silu_rule(z, sz)
    again = ((m.weight * y) * sz).to(h.dtype)
    assert torch.equal(again, o)
    keep[L, "o"], keep[L, "y"], keep[L, "fo"] = B16(h), B16(y), B16(o)
    keep[L, "f"] = f.reshape(-1).cpu().numpy()


def step(t):
    keep.clear()
    nxt = r.step(torch.tensor([t]), ca, lambda l, h: keep.__setitem__((l, "x1"), B16(h)))
    return int(nxt[0])


keepers = {}
nxt = step(248059)
first = {k: v.copy() for k, v in keep.items()}
conv0 = [B16(c.conv_states[0]).copy() for c in ca.layers[:11]]
rp = np.zeros(65536, dtype=np.int64)
for q, v in rom.items():
    rp[q] = emu.packed(v, 0x40000 + 4 * q)
S = rvhost.initial_states(regs, ram, rp, drom, start - n0)
for q in range(1, 81):                                         # the words of the text buffer, as streams2.py has them
    ws = [text.get(4 * q + i, 0) for i in range(4)]
    if any(ws):
        for x in (0, 1):
            S[9][x, q, :2] = 1 << 24
            for i in range(32):
                S[9][x, q, 2 + i] = 128 * (ws[2 * x] >> i & 1)
                S[9][x, q, 34 + i] = 128 * (ws[2 * x + 1] >> i & 1)
r.write(ca, 0, np.stack([np.asarray(S[L], dtype=np.float32) for L in range(11)]))
toks, allrec = [], [(248059, first)]
while len(toks) < steps:
    toks.append(nxt - TOK0)
    nxt = step(nxt)
    d = {k: v.copy() for k, v in keep.items()}
    allrec.append((toks[-1] + TOK0, d))
    if toks[-1] == emu.BASE["HALT"]:
        break
print("device", dev, torch.cuda.get_device_name(0) if dev == "cuda" else torch.backends.cpu.get_cpu_capability(), "reduced sums allowed", torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction)
print("tokens", len(toks), "as my emulator says:", toks == want[:len(toks)])
print({k: (round(v, 4) if isinstance(v, float) else v) for k, v in cnt.items()})
np.savez(f"{out}/conv0.npz", *conv0)
pickle.dump(allrec, open(f"{out}/rec.pkl", "wb"), protocol=5)
print("kept", os.path.getsize(f"{out}/rec.pkl") // 2 ** 20, "MB")
