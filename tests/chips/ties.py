"""Single operations on two stored 32-bit numbers (`Ieee32` of Chip/Lib32.lean): to the nearest number, in the middle to the even one?

    python ties.py OUT.json [--device cuda|cpu]

case      the write to the state where this decides: old number 32 + 3/2^18, new value 128.  128 - old lies in the middle between two 32-bit numbers, and so does the sum behind it
write     every 32-bit number x between 2^-16 and the new value V, for V = 128 and V = 2^24: (V - x) + x must give V again, although both steps may round
step      the same through the library's own function for the recurrent step: key with one row, write gate 1, decay 1: the new state must be V exactly
divide    random pairs x / y of 32-bit numbers: the nearest number?"""
import argparse
import json
import platform

import torch
import torch.nn.functional as F
import transformers
from transformers.models.qwen3_5 import modeling_qwen3_5 as M

ap = argparse.ArgumentParser()
ap.add_argument("out")
ap.add_argument("--device", default="cuda" if torch.cuda.is_available() else "cpu")
a = ap.parse_args()
dev = a.device
rows = []


def rec(what, n, bad, **more):
    rows.append(dict(what=what, cases=int(n), wrong=int(bad), **more))
    print(f"{what:90s} cases {int(n):13,d}  wrong {int(bad):8,d}  " + "  ".join(f"{k}: {v}" for k, v in more.items()), flush=True)


def true32(v):
    """a number in 64 bits, rounded to the nearest 32-bit number on the processor"""
    return v.cpu().to(torch.float32)


POW = torch.tensor([2.0**k for k in range(-200, 200)], dtype=torch.float64, device=dev)        # exact powers of two (ldexp on a card goes through a rounded power)
t = lambda x: torch.tensor(x, dtype=torch.float32, device=dev)  # noqa: E731
old, new = t([32 + 3 / 2**18]), t([128.0])
w = new - old
s = w + old
rec("case: 128 - old = 96 - 2^-16, (96 - 2^-16) + old = 128", 2, int(w.double().item() != 96 - 2.0**-16) + int(s.item() != 128), difference=repr(w.double().item()), sum=repr(s.double().item()))

for V, lo, hi in ((128.0, -16, 7), (2.0**24, -4, 24)):
    n = bad = middle = mid2 = 0
    for e in range(lo, hi):
        x = (torch.arange(1 << 23, device=dev, dtype=torch.int32) + ((127 + e) << 23)).view(torch.float32)
        d = V - x
        r = d + x
        v1 = V - x.double()
        half = v1 - true32(v1).to(dev).double()
        ulp = POW[torch.frexp(v1)[1].long() - 24 + 200]
        n, bad = n + len(x), bad + int((r != V).sum()) + int((d != true32(v1).to(dev)).sum())
        middle += int((half.abs() == ulp / 2).sum())
        v2 = d.double() + x.double()
        mid2 += int((v2 != V).sum())
    rec(f"write: (V - x) + x = V for every 32-bit number x from 2^{lo} to V = {V:g}", n, bad, difference_in_the_middle=f"{middle:,}", sum_not_exact=f"{mid2:,}")

# through the library's own step
g = torch.Generator().manual_seed(5)
n = bad = 0
N = 128
for V, lo, hi in ((128.0, -16, 7), (2.0**24, -4, 24)):
    for k in range(40):
        x = (torch.randint(0, 1 << 23, (8, N, N), generator=g, dtype=torch.int32) + ((127 + torch.randint(lo, hi, (8, N, N), generator=g, dtype=torch.int32)) << 23)).view(torch.float32)
        x[0, :, 0] = 32 + 3 / 2**18
        key = torch.zeros(1, 1, 8, N)
        r = torch.randint(0, N, (8,), generator=g)
        key[0, 0, torch.arange(8), r] = 128.0
        val = torch.full((1, 1, 8, N), V)
        bf = lambda z: z.to(dev).to(torch.bfloat16)  # noqa: E731
        beta = bf(torch.full((1, 1, 8), 128.0)).sigmoid()
        gg = -torch.zeros(8, device=dev).exp() * F.softplus(bf(torch.zeros(1, 1, 8)).float() - 110)
        out, S = M.torch_recurrent_gated_delta_rule(bf(key), bf(key), bf(val), g=gg, beta=beta, initial_state=x[None].to(dev).clone(), output_final_state=True, use_qk_l2norm_in_kernel=True)
        S = S[0].float().cpu()
        here = S[torch.arange(8), r]
        n, bad = n + here.numel(), bad + int((here != V).sum())
        other = torch.ones(8, N, dtype=torch.bool)
        other[torch.arange(8), r] = False
        n, bad = n + int(other.sum()) * N, bad + int((S[other] != x[other]).sum())
rec("step: the row of the key holds V exactly, the 127 other rows are as before", n, bad)

G = torch.Generator(device=dev).manual_seed(3)
n = bad = 0
for k in range(24):
    r = lambda hi: torch.randint(0, hi, (1 << 22,), generator=G, device=dev, dtype=torch.int32)  # noqa: E731
    x, y = (((127 + r(61) - 30) << 23) | r(1 << 23)).view(torch.float32), (((127 + r(61) - 30) << 23) | r(1 << 23)).view(torch.float32)
    z = x / y
    n, bad = n + len(x), bad + int((z.cpu() != true32(x.cpu().double() / y.cpu().double())).sum())
rec("divide: x / y for two 32-bit numbers, the nearest number", n, bad)
chip = torch.cuda.get_device_name(0) if dev == "cuda" else ([x.split(":")[1].strip() for x in open("/proc/cpuinfo") if x.startswith("model name")] or [platform.processor()])[0]
info = {"device": dev, "chip": chip, "torch": torch.__version__, "transformers": transformers.__version__}
json.dump({"machine": info, "tests": rows}, open(a.out, "w"), indent=1)
print(info)
