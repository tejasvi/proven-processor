"""Single operations of the layer code against the rules `Arith`, `RowRule` (one and two terms), `StateRule`, `ReadRule`, by themselves.   usage: python3 prims.py DEV"""
import sys, time
import torch, torch.nn.functional as F
dev = sys.argv[1]
B = torch.bfloat16
print("device", dev, torch.cuda.get_device_name(0) if dev == "cuda" else torch.backends.cpu.get_cpu_capability(), torch.__version__)
pat = torch.arange(65536, dtype=torch.int32, device=dev).to(torch.int16).view(B)
fin = torch.isfinite(pat.float())
y = pat[fin]
d = y.double()


def rb_bits(f):
    """a 32-bit number -> the pattern of the nearest 16-bit number, ties to even, with whole numbers only (the lower half of the pattern decides)"""
    i = f.contiguous().view(torch.int32).to(torch.int64) & 0xFFFFFFFF
    hi, lo = i >> 16, i & 0xFFFF
    return hi + ((lo > 0x8000) | ((lo == 0x8000) & (hi % 2 == 1))).long()


bits = lambda t: t.contiguous().view(torch.int16).to(torch.int64) & 0xFFFF
same = lambda a, b: (a == b) | (((a & 0x7FFF) == 0) & ((b & 0x7FFF) == 0))      # plus and minus zero count as the same


# activations over all 16-bit numbers, also with a 32-bit result
for name, v in (("silu, 16-bit result", F.silu(y).double()), ("silu, 32-bit result", F.silu(y.float()).double())):
    print(name, "numbers", len(y), "y >= 128 not kept:", int(((d >= 128) & (v != d)).sum()), "; y <= -128 or 0 not 0:", int((((d <= -128) | (d == 0)) & (v != 0)).sum()))
v = torch.sigmoid(y).double()
print("sigmoid: y >= 128 not 1:", int(((d >= 128) & (v != 1)).sum()), "; y <= -128 not 0:", int(((d <= -128) & (v != 0)).sum()))
# rounding of every 32-bit number
t0 = time.time()
bad = n = 0
step = 1 << 24
for a in range(-2 ** 31, 2 ** 31, step if dev == "cuda" else 16 * step):
    f = torch.arange(a, a + step, dtype=torch.int64, device=dev).to(torch.int32).view(torch.float32)
    f = f[torch.isfinite(f)]
    if not len(f):
        continue
    ok = bits(f.to(B)) == rb_bits(f)
    bad += int((~ok).sum()); n += len(f)
print("32 to 16 bits: numbers", n, "not the nearest one, ties to even:", bad, f"{time.time() - t0:.0f} s")
# sums and products of all pairs of 16-bit numbers
t0 = time.time()
big = d.abs() < 2.0 ** 126
z = y[big]
zd = z.double()
sb = pb = m_ = 0
rows = torch.arange(len(z), device=dev)
part = rows if dev == "cuda" else rows[:: 397]
for i in part.split(64 if dev == "cuda" else 16):
    a, ad = z[i][:, None], zd[i][:, None]
    s = a + z[None]
    e = (ad + zd[None]).float()                        # exact in 64 bits unless the two lie more than 2^45 apart; then the 32-bit sum
    sb += int((~same(bits(s), rb_bits(e))).sum())
    p = a * z[None]
    q = (ad * zd[None]).float()                        # exact in 64 bits, then to 32
    small = q.abs() < 2.0 ** -126
    pb += int((~(same(bits(p), rb_bits(q)) | small)).sum())
    m_ += s.numel()
print("pairs", m_, "; sum not the rounded 32-bit sum:", sb, "; product not the rounded exact product (those below 2^-126 left out):", pb, f"{time.time() - t0:.0f} s")
# key and query with one or two places of 128
import transformers.models.qwen3_5.modeling_qwen3_5 as M5
one = torch.zeros(128, 128, device=dev); one[torch.arange(128), torch.arange(128)] = 128
k = M5.l2norm(one)
print("key with one 128: normed to", sorted(set(k[one > 0].tolist())), "others", sorted(set(k[one == 0].tolist())))
q1 = (M5.l2norm(one) / 128 ** 0.5)[one > 0].double()
print("query with one 128: |f^2 * 128 - 1| * 2^20 =", float((q1 ** 2 * 128 - 1).abs().max()) * 2 ** 20)
two = torch.zeros(127 * 64, 128, device=dev); r = torch.arange(127 * 64, device=dev)
two[r, r % 127] = 128; two[r, (r % 127) + 1 + (r // 127) % (127 - r % 127)] = 128
q2 = (M5.l2norm(two) / 128 ** 0.5)[two > 0].double()
print("query with two: |16 f - 1| * 2^20 =", float((q2 * 16 - 1).abs().max()) * 2 ** 20)
# the decay numbers
a = torch.tensor([0.0, 110.0, 238.0], device=dev, dtype=B)
dt = torch.tensor([-110.0], device=dev, dtype=B); al = torch.zeros(1, device=dev, dtype=B)
g = (-al.float().exp() * F.softplus(a.float() + dt)).exp()
print("decay for 0, 110, 238:", g.tolist(), "; half off by * 2^21:", abs(float(g[1].double()) * 2 - 1) * 2 ** 21)
# the write with any old number of the allowed kind, in the order of the code
G = torch.Generator(device=dev).manual_seed(1)
N = 200000
old = torch.where(torch.rand(N, generator=G, device=dev) < 0.5, 128 * 2.0 ** -torch.randint(0, 81, (N,), generator=G, device=dev).float() * (1 + 2.0 ** -20 * (torch.rand(N, generator=G, device=dev) - 1)),
                  torch.tensor([0.0, 128.0, 16777216.0], device=dev)[torch.randint(0, 3, (N,), generator=G, device=dev)])
res = {}
for new in (0.0, 128.0, 16777216.0):
    for dec in g.tolist():
        S = old * dec
        kk = float(k[0, 0])
        kv = S * kk
        delta = (new - kv) * 1.0
        S2 = S + kk * delta
        fit = (new == 0) | (old <= new)
        res[new, round(dec, 3)] = int((fit & (S2 != new)).sum())
print("write: old numbers", N, "; result not the new number:", res)
