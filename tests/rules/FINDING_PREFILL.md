# The prefill kernel of flash-linear-attention 0.6.2 and the machine in the weights

Status: internal note of 31 December 2026. Nobody has been contacted.

When many tokens go through the layers in one call ("prefill") and the package flash-linear-attention 0.6.2 is installed, the published model no longer
computes what its circuit says. A number that stood in a state row before the call, and is overwritten with 0 inside the same block of 64 tokens, is then
read as about one ten-thousandth of the old number instead of 0.

**Smallest program.** The state holds x5 = 1. The code is `00200293` (x5 = 2), `00028313` (x6 = x5), `00100073` (stop). Its 14 tokens go through the layers in one
call. Behind the token F0(2) the register x5 is read; bit 0 comes out as 0.00010633 instead of 0 (after layer 5 of 43, column 2912). Four numbers of
216,832 differ, and the output head still picks the right token. Data: `runs/results/compare/minimal2_fla062_prefill`.

**The same without a model:** `rules/tests/prefill_min.py`, one state row and two tokens. Where 128 was replaced by 0, the read gives 0.0012054; an unreplaced 128 reads as 11.3.

**On longer runs:** 56 programs, 12,983 positions, one prefill call each: 6,013,665 of 201,080,704 numbers differ, and at 4,660 positions the output head picks another
token. A small rest in a query row is enough: the norm inside the head brings it back to full size.

**Cause.** `fla/ops/common/chunk_o.py`, line 161, multiplies the reads from older tokens by the scale 1/sqrt(128) in 32 bits and the reads from the same block by this
scale rounded to 16 bits, so the two parts of the same number no longer cancel:

    0.6.2                     b_o = b_o * scale + tl.dot((b_A * scale).to(b_v.dtype), b_v)
    0.5.0, 0.5.1, 0.5.2,
    0.6.0, 0.6.1              b_o = b_o * scale + tl.dot(b_A.to(b_v.dtype), b_v) * scale

**Counter-test.** With this line of 0.6.2 changed back, the 12,983 positions agree in every number. Release 0.5.2, which the model's author used, agrees as well. (0.5.0, 0.5.1, 0.6.0
and 0.6.1 were only read, not run.)

| kernel | one token at a time | prefill |
|---|---|---|
| transformers 5.27.1, its own PyTorch kernels | 0 of 3,035,988,736 | 0 of 2,338,022,016 |
| flash-linear-attention 0.5.2 | 0 of 38,967,808 | 0 of 201,080,704 |
| flash-linear-attention 0.6.2 | 0 of 201,080,704 | **6,013,665 of 201,080,704** |
| 0.6.2 with the line changed back | not run | 0 of 201,080,704 |

**Rule that is broken.** ReadRule (rules/RULES.md): a read is within a relative 2^-20 of the state's number times one factor, so a 0 in the state is read as 0. The rules and
the theorem speak about one token at a time; there the package is exact.

**What a user has to do.** Feed the machine's tokens one at a time, as generation does. Whoever puts a finished run back into a prompt should prefill it with the kernels of transformers or
with a release up to 0.6.1. Text prompts in front of the first run were not tested with 0.6.2.

**Versions.** torch 2.9.1 (CUDA 12.9), triton 3.5.1, transformers 5.27.1, NVIDIA L4. Wheels by sha256: fla_core 0.6.2 `8b061ad4dd4aba3f9ddf91dbd75aed1fe4473a011d12d2251df52a19530e7e4a`,
flash_linear_attention 0.6.2 `605fdb1675046fdf7e068bbbd5892b63ee6b20555c2e538fc9745370cbb30105`, fla_core 0.5.2 `5e830c85bad3d0d34677f98ac7074d08687a3756f0f0499d95ceb96eb6920761`,
flash_linear_attention 0.5.2 `dcf405d81f5426393b59037097aa700d0f4a841465d5028d5aa543f4502f2400`.
