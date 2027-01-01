# Do the chips do what the theorem assumes?

The theorem assumes three things of a library (`proofs/src/Chip/Lib32.lean`).

- **(A) Sums** (`Sum32 Op32`): the products of a row are added two partial sums at a time, in any order. A product, and every addition of two numbers that are not 0, gives the true value where 24 significant bits are enough, and otherwise a number that is off
  by at most one part in 2^23. The library may round after every addition, after every product, after two products at once, or only at the end.
- **(B) Single operations** (`Ieee32`): an addition, a product or a division of two stored 32-bit numbers gives the nearest 32-bit number, and in the middle between two the even one.
- **(C) Functions** (`Lib`): a few values and error bounds of SiLU, sigmoid, inverse root, softplus and exponential, and that their results are 32-bit numbers.

This page says what the makers of nine chips write about it, and what we measured. On all nine the rules that follow from these three things were also tested directly (`../rules/`).

**Answer.** (A) fits what is written or measured for all nine chips, as far as the chip itself goes. Two limits, both known from those direct tests and both choices of the library, not of the chip: on ARM Neoverse-V2 PyTorch 2.6 to 2.11 store partial sums in 16 bits (2.12 and 2.13 do so with two or more tokens in a call),
and with PyTorch's default setting NVIDIA cards do so in some calls with many tokens. There (A) is false. For NVIDIA's matrix units (A) is no promise of the maker but follows from a published model of these units (section 2). (B) is promised by the makers and
held in every test. (C) held on the L4 and on an AMD EPYC for every input that it speaks about. One step needs care: a card divides by a plain number with two roundings, not one (section 5).

## 1. Sums, chip by chip

"Nearest" means to the nearest 32-bit number, ties to even. Numbers below 2^-126, which some of these instructions count as 0, do not occur in the machine's rows while a program runs: the products lie between 2^-87 and 2^89. (In a conversation one mark falls below, in a
call with more than 112 text tokens, and does no harm: `CHAT_TEST.md`.)

| chip | what adds the 16-bit products in PyTorch 2.9.1 | each addition | what (A) rests on |
|---|---|---|---|
| NVIDIA L4 (Ada) | one token in a call: ordinary 32-bit fused multiply-adds. Two tokens and more: the 16-bit matrix unit, 8 products and the running sum in one addition | nearest. Matrix unit: cut off, see section 2 | One token: **promise** for the rounding of these instructions [1]; that the library takes them is **our test**. Matrix unit: **published model** [2], which our probes on the L4 confirm |
| NVIDIA A100 (Ampere) | not observed which of the two; the matrix unit is the same as in the L4's generation | as above | the same **published model** [2]; tested directly as the rule for sums in `../rules/` |
| NVIDIA T4 (Turing) | its matrix unit has no bfloat16 ([1]: the instruction asks for generation 8.0, the T4 has 7.5), so 32-bit multiply-adds | nearest | **promise** for the instructions [1]; that the library takes them is concluded, not observed |
| Intel Sapphire Rapids | AMX `TDPBF16PS`, or AVX-512 `VDPBF16PS` | nearest, in every accumulation; even and odd products apart, joined at the end | **promise** [3], [4] |
| Intel Cascade Lake | no 16-bit instructions: numbers widened to 32 bits, `VFMADD...PS` | nearest, one rounding for product and sum | **promise** [5]; also tested here |
| Intel Haswell | the same with AVX2 | nearest | **promise** [5] |
| AMD EPYC Genoa | `VDPBF16PS` (the library names its kernel `avx512_core_bf16`) | nearest, the upper pair first | **only our test**: `dot_x86.c` asked the instruction itself, 100,000,000,000 cases, none different from two multiply-adds to nearest. We did not find AMD's own text |
| ARM Neoverse-N1 | no 16-bit instructions: widened, `FMLA` | nearest (the default of the control register) | **promise** [6] |
| ARM Neoverse-V2 | `BFMMLA`, `BFDOT` | rounded to odd: an inexact result gets a last bit 1, so it is one of the two neighbours | **promise** for the instruction [7], [8]. But the library stores the running sum in 16 bits behind each block: there (A) is **false** with PyTorch 2.6 to 2.11, and with two or more tokens in a call also with 2.12 and 2.13 |
| the same, oneDNN switched off | OpenBLAS (`sbgemm`) takes over, also with `BFMMLA`; partial sums in 32 bits [13] | rounded to odd, as above | **promise** for the instruction; that OpenBLAS is used follows from the source; tested directly in `../rules/` |
| the same, PyTorch 2.12.0, one token in a call | oneDNN's kernel `gemm:jit:bf16` (named in its log); on ARM this is a plain loop, numbers widened to 32 bits [13] | nearest | **promise** for 32-bit arithmetic; the loop follows from the source; tested directly in `../rules/` |
| the same, PyTorch 2.16.0 | one token in a call: not oneDNN, so OpenBLAS as above, by the source; more tokens: the kernel `kai` (named in the log) | the first as above; of `kai` not looked up | our tests (section 3, and `../rules/`) |

Rounding to odd, and cutting off, give one of the two neighbours of the true value. Both are off by less than one unit of the 24th place, which is at most one part in 2^23, and exact when nothing is lost. So both fit (A).
A promise for an instruction is not a promise that the library uses it. On the L4, the EPYC and the Cascade Lake we asked the library itself (section 3); on the other six the rule for sums was tested directly in `../rules/`.

**What the library promises.** oneDNN, which computes these products on the processors, adds in 32 bits by default ("strict"); "some partial accumulators can be rounded to the src/dst datatype in memory" is what it says of the mode "relaxed" [9]. The manuals of
3.7 and 3.10, which come with PyTorch 2.9.1 and 2.11.0, say this, too. PyTorch does not ask for "relaxed": version 2.9.1 sets no such mode, and oneDNN's default is strict [12]. So the kernel on Neoverse-V2 breaks the promise of its own library. It does not declare that it
knows these modes, and oneDNN lets such a kernel through for each of them [12]. The cause lies below, in the Arm Compute Library: up to 52.6.0 it cut such a product into blocks without a 32-bit buffer for the partial sums. Version 53.0.0 no longer cuts ("Same for BF16BF16 cases" [14]), and
PyTorch brings it from 2.14.0 on. oneDNN also says that the last step, from 32 to 16 bits, is only guaranteed to give one of the two neighbours [10]. That it gives the nearest one is therefore a question for tests; it did
on all eight other chips and, for every 32-bit input, in PyTorch's own conversion on the L4 and the EPYC.

## 2. The matrix units of NVIDIA

**In NVIDIA's words** [1], for bfloat16: "Accumulation of the intermediate values is performed with at least single precision. The accumulation order, rounding, and handling of subnormal inputs are unspecified." This is a promise, too, and it gives one thing: no partial sum is
kept with fewer than 24 bits. It does not say how far one addition may be off, nor that a sum with few bits is exact. So it is less than (A).

**What fills the gap** is a study [2] that built models of these units and compared them with nine cards, bit by bit, on ten million random inputs each. For bfloat16 on A100 and Ada: up to 8 products and the running sum are lined up to the largest exponent, cut off 24 places
behind it (one place more than a 32-bit number has), added in one go, and cut to 24 bits. On the H100 and B200: 16 products, and one place more. A later card or driver is covered by neither.

**The L4 does this.** Four rows that tell the adders apart (1, -1 and small numbers near 2^-24) give with 8 and with 512 tokens exactly the results of this model, 1, 2, 1 and 0 in units of 2^-24. With one token they give 1.5, 1, 2 and 1, as 32-bit multiply-adds to nearest
do and the model cannot. And for 3,072,000 rows with six to nine products, with 2, 8, 64 and 512 tokens in a call, the published model alone gives every result: blocks of eight neighbouring columns, from left to right, with one running sum. Only the matrix with 32 rows is cut into
pieces of 192 columns (64 tokens) or 576 columns (512 tokens); each piece is added in this way, and then the pieces are added to nearest. The theorem speaks about one token in a call, so the matrix unit does not take part in it on the L4.

**Such a step fits (A), and this is proven**, for all inputs inside the range of the format: `blockAdd_sum` in `proofs/src/Chip/LibBlock.lean` has the published unit as a definition and shows that its result is a sum in the sense of `Sum32 Op32`. `unitRow_row` in
`proofs/src/Chip/LibUnit16.lean` does the same for a whole row, block after block, with the limits of the format. The short proof in words is in `CUT_OFF.md`. (`block_chain.c` had built such a chain before, for 10,000,000,000 random cases, and checked each step with whole numbers.)

**The smallest case, and why (A) does not ask for 24-bit partial sums.** Three products in one row: 1.5, 1.5 x 2^-24 and -1.5. With two or more tokens in a call the L4 gives 1 x 2^-24. If every rounded partial sum had to be a 32-bit number, only 0, 1.5, 2 and 4 (x 2^-24) would
be possible, in whatever order. The unit cuts the small product off one place behind the last digit that a 32-bit number between 1 and 2 can have, and -1.5 makes this visible. An earlier form of (A) excluded this result, and so the card; the present one allows it
(`card_block`, `card_example` in the same file).

## 3. Results that (A) forbids: none found

`sums.py` takes rows with 2 to 5 products that are not 0, goes through all orders of adding, and computes the set of results that (A) allows. Nearly half of the rows leave only one possible 16-bit number. For rows with six to nine products it looks for an order that gives the result: simple
orders with every addition to nearest, and the published model of the matrix unit, whose results (A) allows (section 2).

| where | rows | results that (A) forbids |
|---|---|---|
| L4, setting for 16-bit sums off, 1 to 512 tokens | 7,680,000 | 0 |
| the same, six to nine products, 1 token | 3,072,000 | 0: every result is that of a simple order, each addition to nearest |
| the same, six to nine products, 2 to 512 tokens | 3,072,000 | 0: every result is that of the published model |
| L4, PyTorch's default (setting on), 1 and 8 tokens | 4,608,000 | 0 |
| L4, PyTorch's default, 64 and 512 tokens | 3,072,000 | 211,284: the small matrix (32 rows) from 64 tokens on, all matrices with 512 |
| AMD EPYC, 1, 8 and 64 tokens | 6,144,000 | 0 |
| Intel Cascade Lake, 1 and 8 tokens | 4,608,000 | 0 |
| ARM Neoverse-V2, PyTorch 2.14.0, 2.14.1, 2.15.0 and 2.16.0, 1 and 8 tokens | 1,843,200 each | 0 |
| the same, PyTorch 2.12.0 and 2.13.0, 1 token; 8 tokens | 1,228,800; 614,400 each | 0; 160,366 each |
| the same, PyTorch 2.9.1, 1 token; 8 tokens | 1,228,800; 614,400 | 277,692; 160,366 |
| controls: sums in 32 bits; the block model | 3,600,000 | 0, as it must be |
| controls: partial sums in 16 bits; blocks cut off 22 or 20 places behind the largest exponent | 3,600,000 | 525,242 caught |

Sums of 32-bit numbers, as in the recurrent step and in the norms (`.sum`), compared on the 32-bit result itself: L4 1,474,560 rows, EPYC 737,280, none forbidden.

## 4. Single operations

**The makers.** NVIDIA: an addition or product "with no rounding modifier defaults to round-to-nearest-even", and instructions with such modifiers "are IEEE-754 compliant" [1]. Intel: these instructions round as the control register says, whose default is to nearest, ties to
even [5]; ARM the same [6]. So (B) is a promise, as long as nobody changes the control register; the tests show that it stands at nearest.

| test | L4 | EPYC | Cascade Lake |
|---|---|---|---|
| products, sums and differences of two 32-bit numbers, half-way cases included (`sums.py`, "single") | 4,026,531,840 | 503,316,480 | |
| quotients of two 32-bit numbers (`ties.py`) | 100,663,296 | 100,663,296 | 100,663,296 |
| (V - x) + x = V, for every 32-bit number x from 2^-16 to V = 128 and from 2^-4 to V = 2^24 (`ties.py`) | 427,819,008 | 427,819,008 | 427,819,008 |
| the same through the library's own recurrent step (`ties.py`) | 10,485,760 | 10,485,760 | 10,485,760 |
| every line of the recurrent step, each result against whole-number arithmetic (`../lines/step_lines.py`) | 19,485,174 | 97,521,055, five runs on the library's three paths | |

None of these results was wrong. The third line is the write to the state, where the rounding in the middle decides. Old number 32 + 3/2^18, new value 128: the difference 96 - 1.5 x 2^-17 lies in the middle between two 32-bit numbers, the even one is 96 - 2^-16, and adding the old number gives
128 - 2^-18, again a middle, whose even neighbour is 128. A machine that rounded halves towards zero would leave 128 - 2^-17 in the machine's memory.

**A product and the addition behind it.** Within one compiled kernel NVIDIA's compiler may join them: such sequences "may be optimized to use fused-multiply-add instructions" [1], with one rounding instead of two. In PyTorch's ordinary mode every operation is a kernel of its own, and the
product in the last line of the step is rounded first (4,095,991 products on the L4). The definition allows both for this line.

## 5. The functions of `Lib`, every input

| line | inputs | L4 | EPYC | bound in `Lib` |
|---|---|---|---|---|
| `rsqrt_close`: greatest error of rsqrt(x)^2 x | all 1,241,513,984 numbers from 2^-20 up | 4.18 x 2^-24 | 3.00 x 2^-24 | 16 x 2^-24: stays |
| `rsqrt_one`: rsqrt(16384), also as 128 x 128 + 10^-6 | tensors of 1 to 64 numbers | 1/128 | 1/128 | exact |
| `decay_keep`, `decay_half`, `decay_clear` | decay numbers 0, 110, 238, tensors of 1 to 64 numbers | 1, 1/2, 0 | 1, 1/2, 0 | 1, 1/2 up to 2^-23, 0 |
| `exp`: between 0 and 1, and 0 from -128 down | all 2,139,095,040 numbers from 0 down | holds, 0 from -103.973 down | the same | |
| SiLU (result in 16 and in 32 bits), sigmoid | all 65,280 finite 16-bit numbers | hold | hold | |
| `round8`: 32 to 16 bits | all 4,261,412,864 numbers of size 2^-126 or more | nearest, ties to even | the same | |
| `root`: the number by which queries are divided | every quotient x / 128 ** 0.5 in range, 2,102,065,933 | 11.3137087, error 0.57 x 2^-24 | 11.3137083, error 0.57 x 2^-24 | 4 x 2^-24: stays |

NVIDIA guarantees for rsqrt a relative error of at most 2^-22.9 on all its cards [1]; that is 4.29 x 2^-24 in the measure of the first line. On processors PyTorch computes 1 / sqrt(x) with two rounded operations, by its source on x86 and on ARM. The EPYC gave the same numbers on the library's three
paths (AVX-512, AVX2, plain). An Intel Cascade Lake, as a third chip, gave the same numbers as the EPYC in every line.

**32-bit results.** PyTorch's functions write their results to memory as 32-bit numbers, so the line `bits` of `Lib` is true of them by the way they are stored. A compiled kernel that does several functions in a row keeps them in 32-bit registers, on cards and, in lanes of a vector register, on
these processors; there is no wider format in between, and only a product with the addition behind it can be joined (section 4).

**Dividing by a plain number.** PyTorch on a card does not divide: it multiplies with the rounded inverse ("this may lose one bit of precision", says its source [11]). This concerns three lines of the code.

| line | on a card | greatest error | fits `Op32` of the true quotient? |
|---|---|---|---|
| query / 128 ** 0.5 | query x inverse, rounded | | yes, with `root` = 1 / inverse |
| mean of 3,968 and of 128 squares | sum x inverse, rounded | 1.48 x 2^-24 and 0 | yes, all 24-bit numbers tried |
| scores / T | score x inverse, rounded | 2.44 x 2^-24 at T = 32.58; 2.48 at 32.3701 | **no**: above 2 x 2^-24 for 758,849 of 8,388,608 scores at T = 32.58, and at T = 60 an exact quotient does not always stay exact |

So for the scores a proof must allow one constant that is the same for all of them, the true or the rounded inverse of T, and one rounding behind it. The constant is off from 1/T by at most 2^-23 for every T, because two roundings to nearest cannot do more; 1.48 x 2^-24 was the greatest among
600,000 temperatures. Rounding keeps the order: among neighbouring scores no quotient was turned around. `LibSampler.lean` and `LibNorm.lean` say it in this way.

## 6. What was not done

- The A100, T4, Sapphire Rapids, Haswell and both ARM machines were rented for the tests in `../rules/` and are gone. For them this page rests on the documents and on those tests (rule for sums: 78 million rows a run on a card, 76 million on a processor; no wrong result but on Neoverse-V2).
- Which adder works was observed on the L4, from its results. On the EPYC, the Cascade Lake and Neoverse-V2 the library's own log names the kernel that it takes with PyTorch 2.9.1: `avx512_core_bf16`, `gemm:jit:bf16` and `gemm:acl`. Which instruction a kernel uses, and everything of this kind on the other five chips, follows
  the library's source and manual.
- Other kernels for the recurrent step (flash-linear-attention, torch.compile) are not covered here.

## Sources

[1] NVIDIA, Parallel Thread Execution ISA 9.5: `mma`, `wmma`, `fma`, `rsqrt`, and "Instructions that support rounding modifiers are IEEE-754 compliant". https://docs.nvidia.com/cuda/parallel-thread-execution/index.html
[2] F. A. Khattak, M. Mikaitis, Accurate Models of NVIDIA Tensor Cores, arXiv:2512.07004v3, sections 4.1.2 and 4.1.4, Table 4. https://arxiv.org/abs/2512.07004
[3] Intel Software Developer's Manual, `TDPBF16PS`. https://www.felixcloutier.com/x86/tdpbf16ps
[4] the same, `VDPBF16PS`: "Round to nearest even rounding mode is used when doing each accumulation of the FMA. Output denormals are always flushed to zero and input denormals are always treated as zero." https://www.felixcloutier.com/x86/vdpbf16ps
[5] the same, `VFMADD231PS`: "adds the infinite precision intermediate result ... performs rounding". https://www.felixcloutier.com/x86/vfmadd132ps:vfmadd213ps:vfmadd231ps
[6] Arm A64 instructions, `FMLA (vector)`. https://arm.jonpalmisc.com/latest_aarch64/fmla_advsimd_vec
[7] the same, `BFDOT`: "The intermediate single-precision products are rounded before they are summed, and the intermediate sum is rounded before accumulation ... Uses the non-IEEE 754 Round-to-Odd rounding mode, which forces bit 0 of an inexact result to 1". https://arm.jonpalmisc.com/latest_aarch64/bfdot_advsimd_vec
[8] the same, `BFMMLA`. https://www.scs.stanford.edu/~zyedidia/arm64/bfmmla_advsimd.html . With the control bit FPCR.EBF = 1 (newer chips) the two products of a pair are added without rounding between them, and the chosen rounding mode holds; that fits (A) as well.
[9] oneDNN, accumulation mode. https://uxlfoundation.github.io/oneDNN/v3.7/dev_guide_attributes_accumulation_mode.html
[10] oneDNN, data types: the conversion "is guaranteed to be faithfully rounded but not guaranteed to be correctly rounded". https://uxlfoundation.github.io/oneDNN/dev_guide_data_types.html
[12] PyTorch 2.9.1, `aten/src/ATen/native/mkldnn`: no file names an accumulation mode, and the fpmath mode is set for 32-bit inputs only (`Matmul.cpp`, lines 354 to 363); nor does ideep 719d8e6 set one. oneDNN 3.7.1 (8d263e6): `src/common/primitive_attr.hpp`, line 521 (default strict), `primitive_attr.cpp`,
lines 168 to 171 (a kernel that does not declare the mode passes for strict, relaxed and any), `src/cpu/aarch64/matmul/acl_matmul.cpp`, lines 96 and 97 (what the ARM kernel declares).
[13] PyTorch 2.9.1, `aten/src/ATen/native/CPUBlas.cpp`, lines 352 to 383, and `cmake/Modules/FindBLAS.cmake`, lines 343 to 347; the official ARM build brings OpenBLAS 0.3.30, whose `driver/others/dynamic_arm64.c` (lines 173, 397 to 402) takes the kernels of the Neoverse-N2 on a V2, and
`kernel/arm64/sbgemm_kernel_8x4_neoversen2_impl.c`, line 35, uses `svbfmmla`. oneDNN 3.11.2 (03c022d3, in PyTorch 2.12.0): `src/cpu/gemm/gemm.cpp`, lines 286 to 322 (no branch for ARM), and `src/cpu/gemm/bf16/ref_gemm_bf16.cpp`, `kernel_mxn`. With PyTorch 2.15.0 and 2.16.0 one row on an ARM Neoverse is not given to oneDNN (`aten/src/ATen/native/mkldnn/Matmul.cpp`, lines 293 and 290), so it goes on to OpenBLAS. The names of the other kernels are from the log of our own run, `results/arm/smallest_case.txt`.
[14] Arm Compute Library 53.0.0, `src/core/NEON/kernels/arm_gemm/gemm_interleaved.hpp`, lines 696 to 711 (`get_k_block_size`); the case is missing in 52.6.0. Versions in PyTorch: `.ci/docker/common/install_acl.sh` of each release (52.6.0 in 2.10.0 to 2.13.0, 53.2.0 in 2.14.0 to 2.16.0).
[11] PyTorch 2.9.1, `aten/src/ATen/native/cuda/BinaryDivTrueKernel.cu`; the mean: `ReduceMomentKernel.cu`, `SharedReduceOps.h` (`MeanOps`); the inverse root: `vec512_float.h`, `vec256_float.h`, `vec128_float_neon.h`.
[3] to [8] are copies of the makers' manuals on other sites; the makers' own pages are not readable without their viewers.
