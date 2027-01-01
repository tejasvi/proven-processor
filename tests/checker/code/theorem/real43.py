"""The whole published model, all 43 layers in the public implementation, one token at a time, one sequence; the next token is the one with the greatest score among all 478,656 rows.
First ordinary text, then the closing mark of a tool call; my host code writes program, memories and registers into the states of the eleven added layers; from then on only what the model says.
Compared: the tokens with my emulator; registers and memory at the end; the last eight numbers of the SHA-256 program with hashlib; the states of the 24 original recurrent layers before and after, bit for bit.
usage: python3 real43.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR sha256.words LENGTHS SEED      LENGTHS: message lengths, for example 55,3; w for a mixed program      (DEFAULT=1: PyTorch's own setting for 16-bit sums)"""
import hashlib, os, random, sys, time
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from transformers import AutoConfig, AutoTokenizer, DynamicCache, Qwen3_5ForCausalLM
import emu, rvhost
path, R = sys.argv[1], random.Random(int(sys.argv[6]))
torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = bool(os.environ.get("DEFAULT"))
TOK0, CLOSE = 248320, 248059
m = Qwen3_5ForCausalLM.from_pretrained(path, dtype=torch.bfloat16).eval().to("cuda")
cfg = m.config
kinds = list(cfg.layer_types)
print("layers", len(m.model.layers), {k: kinds.count(k) for k in set(kinds)}, "rows of the head", tuple(m.lm_head.weight.shape), "GB on the card", round(torch.cuda.memory_allocated() / 2 ** 30, 1), "reduced precision allowed:",
      torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction, flush=True)
assert len(m.model.layers) == 43
LIN = [L for L in range(11, 43) if kinds[L] == "linear_attention"]
words = [int(x, 16) for x in open(sys.argv[4]).read().split()]
pr = [p for p in range(2, 312) if all(p % q for q in range(2, p))]


def root(n, k):
    lo, hi = 0, 1 << 41
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if mid ** k <= n << 32 * k else (lo, mid)
    return lo % 2 ** 32


const = [root(p, 3) for p in pr[:64]] + [root(p, 2) for p in pr[:8]]


@torch.no_grad()
def step(x, ca, top=False):
    s = m(input_ids=x, cache=ca, use_cache=True).logits[:, -1].float()
    t = s.topk(2, -1)
    return t.indices[:, :1], t.values[0, 0] - t.values[0, 1]


def registers(st4):
    out = []
    for port in (0, 2, 4):
        v = [0]
        for r in range(1, 32):
            w = 0
            for i in range(32):
                cols = range(rvhost.REG_COL[i], rvhost.REG_COL[i + 1] if i < 31 else rvhost.REG_COL[i] + 1)
                y = sum(float(st4[port, r, c]) for c in cols)
                assert y in (0.0, 128.0), y
                w |= int(y == 128.0) << i
            v.append(w)
        out.append(v)
    return out


tk = AutoTokenizer.from_pretrained(path)
for what in sys.argv[5].split(","):
    ram = np.array([R.getrandbits(32) for _ in range(8192)], dtype=np.int64)
    drom = np.array([R.getrandbits(32) for _ in range(32768)], dtype=np.int64)
    regs = [0] + [R.getrandbits(32) for _ in range(31)]
    if what == "w":                                              # a mixed program: every kind of instruction
        msg, prog, a = None, {}, emu.asm
        regs[1], regs[2] = 0x400, 0x20000
        w = 200
        for _ in range(150):
            c = R.random()
            hi = R.randrange(8, 32)
            if c < 0.45:
                k = R.choice([*emu.F3R, *emu.F3M])
                prog[w] = a(k, hi, R.randrange(32), R.randrange(32))
            elif c < 0.6:
                prog[w] = a(R.choice([*emu.F3I]), hi, R.randrange(32), R.randrange(-2048, 2048))
            elif c < 0.75:
                op = R.choice(["sb", "sh", "sw"]); k = 1 << emu.F3S[op]
                prog[w] = a(op, R.randrange(32), k * (R.randrange(0, 64) // k), 1)
            elif c < 0.9:
                op = R.choice([*emu.F3L]); k = 1 << (emu.F3L[op] & 3)
                prog[w] = a(op, hi, k * (R.randrange(0, 64) // k), R.choice([1, 2]))
            else:
                prog[w] = a(R.choice([*emu.F3B]), R.randrange(32), R.randrange(32), 4)
            w += 1
        prog[w], start = 0, 200
    else:
        msg = bytes(R.randrange(256) for _ in range(int(what)))
        blk = msg + b"\x80" + bytes(55 - len(msg)) + (8 * len(msg)).to_bytes(8, "big")
        for i in range(16):
            ram[i] = int.from_bytes(blk[4 * i:4 * i + 4], "little")
        drom[:72] = const
        prog, start = dict(enumerate(words)), 0
    rom = np.zeros(65536, dtype=np.int64)
    for i, v in prog.items():
        rom[i] = emu.packed(v, 0x40000 + 4 * i)
    ca = DynamicCache(config=cfg)
    text = tk("Please run this program on your processor and tell me the eight numbers that it writes.")["input_ids"] + [CLOSE]
    for t in text:
        nxt, _ = step(torch.tensor([[t]], device="cuda"), ca)
    first = int(nxt) - TOK0
    S = rvhost.initial_states(regs, ram, rom, drom, start)
    for L in range(11):
        st = ca.layers[L].recurrent_states[0]
        assert st.dtype == torch.float32
        st[0].copy_(torch.from_numpy(np.asarray(S[L], dtype=np.float32)).to("cuda"))
    before = {L: ca.layers[L].recurrent_states[0].clone() for L in LIN}
    filled = sum(int((v != 0).sum()) for v in before.values())
    e = emu.Emu(dict(prog), ram.tolist(), drom.tolist(), {}, regs, 0x40000 + 4 * start, 0)
    want = [emu.BASE["GO"]] + e.run(10 ** 6)
    seen, lead = [], []
    t0 = time.time()
    for t in range(len(want)):
        seen.append(nxt)
        nxt, d = step(nxt, ca)
        lead.append(d)
    got = (torch.cat(seen, 1)[0] - TOK0).tolist()
    lead = float(torch.stack(lead[:-1]).min())                   # behind the end mark the model may say what it likes
    same = all(torch.equal(before[L], ca.layers[L].recurrent_states[0]) for L in LIN)
    st4 = ca.layers[4].recurrent_states[0][0].float().cpu().numpy()
    rg = registers(st4)
    mem = np.zeros(8192, dtype=np.int64)
    for L in (6, 7):
        st = ca.layers[L].recurrent_states[0][0].float().cpu().numpy()
        bits = st[:, :, 2:34] + st[:, :, 34:66]
        assert np.isin(bits, (0.0, 128.0)).all()
        wd = ((bits == 128.0).astype(np.int64) << np.arange(32)).sum(-1)
        for h2 in range(32):
            for r in range(128):
                mem[(L - 6) * 4096 + 32 * r + 16 * (h2 % 2) + h2 // 2] = wd[h2, r]
    should = [e.mem.get(i, int(ram[i])) for i in range(8192)]
    print("text tokens", len(text), "start token said by the model itself:", first == emu.BASE["GO"], "; program", "mixed, %d words" % len(prog) if msg is None else "SHA-256 of %d bytes" % len(msg), "; tokens", len(got),
          "as my emulator says:", got == want, "; smallest lead of the chosen token", lead, "; registers at the end, three copies:", all(v == [int(q) for q in e.x] for v in rg), "; all 8,192 words of the memory:", mem.tolist() == should,
          "; original recurrent layers:", len(LIN), "with", filled, "numbers that are not 0, unchanged bit for bit:", same, "; seconds", round(time.time() - t0), flush=True)
    if msg is not None:
        out, p = [], []
        for x in got:
            name = emu.tname(x) if x >= 0 else "text"
            f, v = name.split("(")[0], int(name.split("(")[1][:-1]) if "(" in name else 0
            if f == "V":
                p.append(v)
                continue
            if f == "F0":
                out.append(emu.sx(v, 15) % 2 ** 32)
            elif f == "F1":
                out.append(emu.sx(p[0] + (v << 15), 30) % 2 ** 32)
            elif f == "F2":
                out.append((p[0] + (p[1] << 15) + (v << 30)) % 2 ** 32)
            p = []
        d = "".join("%08x" % x for x in out[-8:])
        print("   last eight numbers", d, "hashlib", hashlib.sha256(msg).hexdigest(), "equal:", d == hashlib.sha256(msg).hexdigest(), flush=True)
    del ca, before
