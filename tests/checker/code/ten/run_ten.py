"""Own short programs of the ten register instructions on the published layers; keeps the stream in front of and behind every feed-forward
part of layers 4 to 9.

usage: python3 run_ten.py MODEL_DIR HARNESS_DIR OUT_DIR SEED N_PROGRAMS N_INSTRUCTIONS
Only the format of the initial states (rvhost.initial_states) is taken from the harness; programs, decoded words, emulator and token
expectations are written here.  Output: OUT_DIR/x.npy (part, position, column) patterns for parts 10 .. 21, OUT_DIR/meta.json.
"""
import json, os, random, sys, time
import numpy as np
import torch
from transformers import AutoConfig, DynamicCache, Qwen3_5ForCausalLM

model, harness, out, seed, B, N = sys.argv[1], sys.argv[2], sys.argv[3], *map(int, sys.argv[4:7])
sys.path.insert(0, harness)
from rvhost import initial_states  # noqa: E402

M = 0xFFFFFFFF
OPS = {"add": 13, "sub": 14, "sll": 15, "slt": 16, "sltu": 17, "xor": 18, "srl": 19, "sra": 20, "or": 21, "and": 22}
TOK0 = 248320
V, F0, F1, F2, J, R = 0, 1 << 15, 2 << 15, 3 << 15, (3 << 15) + 4, (3 << 15) + 4 + (1 << 16)
one = R + (1 << 16) + 512 + 8 + 16 + 16 + 128 + 256        # NT, ST0, ST1, SS0, SS1, HALT, GO, SC
NT, GO = one, one + 6


def sgn(v):
    return v - (1 << 32) if v >> 31 else v


def alu(op, a, b):
    s = b % 32
    return {"add": (a + b) % 2 ** 32, "sub": (a - b) % 2 ** 32, "sll": a * 2 ** s % 2 ** 32, "srl": a // 2 ** s,
            "sra": sgn(a) // 2 ** s % 2 ** 32, "slt": 1 if sgn(a) < sgn(b) else 0, "sltu": 1 if a < b else 0,
            "xor": (a | b) - (a & b), "or": a + b - (a & b), "and": a & b}[op]


RICH = os.environ.get("RICH", "") == "1"      # also fill the digit registers and the text buffer, and choose operands whose sum is an address in it
rng = random.Random(seed)
EDGE = [0, 1, 2, 31, 32, 33, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF, 0xFFFFFFFE, 0xFFFF0000, 0x0000FFFF, 0x55555555, 0xAAAAAAAA, 0x3FFF, 0x4000,
        0xFFFFC000, 0xFFFFBFFF, 0x1FFFFFFF, 0x20000000, 0xE0000000, 0xDFFFFFFF, 0x0F0F0F0F, 0xF0F0F0F0]
progs = []
for p in range(B):
    regs = [0] + [rng.choice(EDGE) if rng.random() < 0.45 else rng.getrandbits(32) if rng.random() < 0.7 else rng.getrandbits(rng.randrange(1, 32)) for _ in range(31)]
    if RICH:
        for i in rng.sample(range(1, 32), 12):
            regs[i] = rng.choice([0x8000, 0x20000, 0x8000 | rng.getrandbits(16) << 16, 0]) + rng.randrange(16, 0x510)
    start = rng.randrange(0, 60000)
    ins = []
    ops = [o for _ in range(N // 10 + 1) for o in rng.sample(sorted(OPS), 10)][:N]
    for o in ops:
        ins.append((o, rng.randrange(32) if rng.random() < 0.3 else rng.randrange(1, 8), rng.randrange(32), rng.randrange(32)))
    # expected tokens and, for each position, the instruction whose result is due
    x, toks, cur, n = list(regs), [GO], [], 0
    for o, rd, r1, r2 in ins:
        a, b = x[r1], x[r2]
        v = alu(o, a, b)
        here = dict(op=o, rd=rd, rs1=r1, rs2=r2, a=a, b=b, res=v)
        if n == 63:
            cur.append(dict(here, refresh=1))
            toks.append(R + (start + 63) % 65536)
            start += 63
            n = 0
        if rd == 0:
            rec = [NT]
        else:
            s = sgn(v)
            low, mid, top = v % 2 ** 15, v // 2 ** 15 % 2 ** 15, v // 2 ** 30
            rec = [F0 + low] if -2 ** 14 <= s < 2 ** 14 else [V + low, F1 + mid] if -2 ** 29 <= s < 2 ** 29 else [V + low, V + mid, F2 + top]
            x[rd] = v
        for i in range(len(rec)):
            cur.append(dict(here, place=i))
        toks += rec
        n += 1
    progs.append(dict(regs=regs, ins=ins, toks=toks, cur=cur))
    progs[-1]["start"] = start - 63 * sum(1 for c in cur if "refresh" in c)
T = max(len(p["cur"]) for p in progs)

cfg = AutoConfig.from_pretrained(model)
cfg.layer_types = cfg.layer_types[:11]
cfg.num_hidden_layers = 11
torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
m = Qwen3_5ForCausalLM.from_pretrained(model, config=cfg, dtype=torch.bfloat16).to("cuda").eval()
lm = m.model
keep = {}
for L in range(4, 10):
    lm.layers[L].post_attention_layernorm.register_forward_pre_hook(lambda mod, inp, L=L: keep.__setitem__(2 * L + 2, inp[0].detach()))
    lm.layers[L].register_forward_hook(lambda mod, inp, o, L=L: keep.__setitem__(2 * L + 3, (o[0] if isinstance(o, tuple) else o).detach()))


@torch.no_grad()
def step(ids, cache):
    keep.clear()
    h = lm.embed_tokens(ids)
    for L in range(11):
        h = lm.layers[L](h, position_embeddings=None, attention_mask=None, position_ids=None, cache=cache)
    return m.lm_head(lm.norm(h))[:, -1].argmax(-1)


cache = DynamicCache(config=cfg)
nxt = step(torch.full((B, 1), 248059, device="cuda"), cache)
print("answer to the closing tag", (nxt - TOK0).tolist(), "expected", GO)
g = np.random.default_rng(seed)
for b, p in enumerate(progs):
    rom = np.zeros(1 << 16, dtype=np.int64)
    for i, (o, rd, r1, r2) in enumerate(p["ins"]):
        rom[p["start"] + i] = OPS[o] | (8 * rd) << 8 | (8 * r1) << 16 | (8 * r2) << 24
    ram, drom = g.integers(0, 1 << 32, 1 << 13), g.integers(0, 1 << 32, 1 << 15)
    S = initial_states(p["regs"], ram, rom, drom, p["start"], g.integers(0, 10, (8, 128)) if RICH else None)
    if RICH:                                   # rows 1 .. 80 of the text head: two value heads, eight bytes each
        S[9][0:2, 1:81, :2] = 1 << 24
        S[9][0:2, 1:81, 2:66] = 128 * g.integers(0, 2, (2, 80, 64))
    for L in range(11):
        st = cache.layers[L].recurrent_states[0]
        assert st.dtype == torch.float32 and st.shape == (B, 32, 128, 128)
        st[b].copy_(torch.from_numpy(S[L]).to("cuda", torch.float32))
X = torch.zeros((12, T, B, 1408), dtype=torch.bfloat16, device="cuda")
text = torch.zeros((), device="cuda")
seen = torch.zeros((T + 1, B), dtype=torch.long, device="cuda")
t0 = time.time()
for t in range(T):
    seen[t] = nxt
    nxt = step(nxt[:, None], cache)
    for l in range(10, 22):
        X[l - 10, t] = keep[l][:, 0, 2560:]
        text = torch.maximum(text, keep[l][:, 0, :2560].abs().max().float())
seen[T] = nxt
print("steps", T, "seconds", round(time.time() - t0, 1), "largest absolute text column in front of or behind a feed-forward part", float(text))
seen = (seen - TOK0).cpu().numpy()
bad = 0
for b, p in enumerate(progs):
    w = p["toks"]
    k = min(len(w), T + 1)
    d = [i for i in range(k) if seen[i, b] != w[i]]
    bad += bool(d)
    print("program", b, "tokens compared", k, "first difference", d[:1])
os.makedirs(out, exist_ok=True)
np.save(f"{out}/x.npy", X.view(torch.int16).cpu().numpy().view(np.uint16))
json.dump(dict(cur=[p["cur"] for p in progs], T=T, B=B, seed=seed, tokens_differ=bad, max_text=float(text)), open(f"{out}/meta.json", "w"))
print("programs whose tokens differ from the emulator:", bad)
