## Cases by rule

| run | rounding to 16 bits | activation and gate | sum | norm | write to the state | read from the state | choice of the token | all cases | failures |
|---|---|---|---|---|---|---|---|---|---|
| l4.fla052 | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| l4.fla062 | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| l4.own | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| l4.own.default_sum | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| a100.fla052 | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| a100.fla062 | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| a100.own | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| a100.own.default_sum | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| t4.fla052 | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| t4.fla062 | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| t4.own | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| t4.own.default_sum | 19,724,603 | 10,833,824 | 78,659,197 | 11,438,464 | 251,901,708 | 1,307,706 | 4,430,681,119 | 4,857,979,773 | 0 |
| sapphire_rapids.cpu | 19,724,603 | 10,833,824 | 75,787,261 | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 0 |
| cascade_lake.cpu | 19,724,603 | 10,833,824 | 75,787,261 | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 0 |
| haswell.cpu | 19,724,603 | 10,833,824 | 75,787,261 | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 0 |
| epyc_genoa.cpu | 19,724,603 | 10,833,824 | 75,787,261 | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 0 |
| neoverse_n1.cpu | 19,724,603 | 10,833,824 | 75,787,261 | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 0 |
| neoverse_v2.cpu | 19,724,603 | 10,833,824 | 75,787,261 (**217,438 wrong**) | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 217,438 |
| neoverse_v2.cpu.fpmath_strict | not run | 9,865,579 | 57,107,168 (**218,978 wrong**) | not run | not run | not run | not run | 76,844,107 | 218,978 |
| neoverse_v2.cpu.isa_asimd | not run | 9,865,579 | 57,107,168 (**218,978 wrong**) | not run | not run | not run | not run | 76,844,107 | 218,978 |
| neoverse_v2.cpu.no_onednn | 19,724,603 | 10,833,824 | 75,787,261 | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 0 |
| neoverse_v2.cpu.torch2.10.0 | not run | 9,865,579 | 57,107,168 (**206,894 wrong**) | not run | not run | not run | not run | 76,844,107 | 206,894 |
| neoverse_v2.cpu.torch2.11.0 | 19,724,603 | 10,833,824 | 75,787,261 (**205,333 wrong**) | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 205,333 |
| neoverse_v2.cpu.torch2.12.0 | 19,724,603 | 10,833,824 | 75,787,261 | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 0 |
| neoverse_v2.cpu.torch2.16.0 | 19,724,603 | 10,833,824 | 75,787,261 | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 0 |
| neoverse_v2.cpu.torch2.6.0 | not run | 9,865,579 | 57,107,168 (**218,978 wrong**) | not run | not run | not run | not run | 76,844,107 | 218,978 |
| neoverse_v2.cpu.torch2.7.1 | not run | 9,865,579 | 57,107,168 (**218,978 wrong**) | not run | not run | not run | not run | 76,844,107 | 218,978 |
| neoverse_v2.cpu.torch2.8.0 | not run | 9,865,579 | 57,107,168 (**218,978 wrong**) | not run | not run | not run | not run | 76,844,107 | 218,978 |
| neoverse_v2.cpu.wide | 19,724,603 | 10,833,824 | 75,787,261 | 11,414,656 | 251,901,708 | 1,307,706 | 4,430,643,777 | 4,855,042,847 | 0 |

## Largest share of the allowed error that was used

| run | rounding to 16 bits | activation and gate | sum | norm | write to the state | read from the state | choice of the token |
|---|---|---|---|---|---|---|---|
| l4.fla052 | 0 | 0 | 0.31 | 0 | 0 | 0.12 | 0.17 |
| l4.fla062 | 0 | 0 | 0.31 | 0 | 0 | 0.12 | 0.17 |
| l4.own | 0 | 0 | 0.31 | 0 | 0 | 0.18 | 0.17 |
| l4.own.default_sum | 0 | 0 | 0.31 | 0 | 0 | 0.18 | 0.17 |
| a100.fla052 | 0 | 0 | 0.31 | 0 | 0 | 0.12 | 0.17 |
| a100.fla062 | 0 | 0 | 0.31 | 0 | 0 | 0.12 | 0.17 |
| a100.own | 0 | 0 | 0.31 | 0 | 0 | 0.18 | 0.17 |
| a100.own.default_sum | 0 | 0 | 0.31 | 0 | 0 | 0.18 | 0.17 |
| t4.fla052 | 0 | 0 | 0.31 | 0 | 0 | 0.12 | 0.17 |
| t4.fla062 | 0 | 0 | 0.31 | 0 | 0 | 0.12 | 0.17 |
| t4.own | 0 | 0 | 0.31 | 0 | 0 | 0.18 | 0.17 |
| t4.own.default_sum | 0 | 0 | 0.31 | 0 | 0 | 0.18 | 0.17 |
| sapphire_rapids.cpu | 0 | 0 | 0.31 | 0 | 0 | 0.033 | 0.15 |
| cascade_lake.cpu | 0 | 0 | 0.31 | 0 | 0 | 0.033 | 0.15 |
| haswell.cpu | 0 | 0 | 0.31 | 0 | 0 | 0.033 | 0.15 |
| epyc_genoa.cpu | 0 | 0 | 0.31 | 0 | 0 | 0.033 | 0.15 |
| neoverse_n1.cpu | 0 | 0 | 0.31 | 0 | 0 | 0.033 | 0.15 |
| neoverse_v2.cpu | 0 | 0 | 5.2e+03 | 0 | 0 | 0.033 | 0.15 |
| neoverse_v2.cpu.fpmath_strict |  | 0 | 3.9e+03 |  |  |  |  |
| neoverse_v2.cpu.isa_asimd |  | 0 | 3.9e+03 |  |  |  |  |
| neoverse_v2.cpu.no_onednn | 0 | 0 | 0.31 | 0 | 0 | 0.033 | 0.15 |
| neoverse_v2.cpu.torch2.10.0 |  | 0 | 3.9e+03 |  |  |  |  |
| neoverse_v2.cpu.torch2.11.0 | 0 | 0 | 5.2e+03 | 0 | 0 | 0.033 | 0.15 |
| neoverse_v2.cpu.torch2.12.0 | 0 | 0 | 0.31 | 0 | 0 | 0.033 | 0.15 |
| neoverse_v2.cpu.torch2.16.0 | 0 | 0 | 0.31 | 0 | 0 | 0.033 | 0.15 |
| neoverse_v2.cpu.torch2.6.0 |  | 0 | 3.9e+03 |  |  |  |  |
| neoverse_v2.cpu.torch2.7.1 |  | 0 | 3.9e+03 |  |  |  |  |
| neoverse_v2.cpu.torch2.8.0 |  | 0 | 3.9e+03 |  |  |  |  |
| neoverse_v2.cpu.wide | 0 | 0 | 0.31 | 0 | 0 | 0.033 | 0.15 |

## Rows of the rule for sums

| run | rows whose sum is exact by the rule | of these wrong | other rows with products | outside the bound |
|---|---|---|---|---|
| l4.fla052 | 16,639,323 | 0 | 191,977 | 0 |
| l4.fla062 | 16,639,323 | 0 | 191,977 | 0 |
| l4.own | 16,639,323 | 0 | 191,977 | 0 |
| l4.own.default_sum | 16,639,323 | 0 | 191,977 | 0 |
| a100.fla052 | 16,639,323 | 0 | 191,977 | 0 |
| a100.fla062 | 16,639,323 | 0 | 191,977 | 0 |
| a100.own | 16,639,323 | 0 | 191,977 | 0 |
| a100.own.default_sum | 16,639,323 | 0 | 191,977 | 0 |
| t4.fla052 | 16,639,323 | 0 | 191,977 | 0 |
| t4.fla062 | 16,639,323 | 0 | 191,977 | 0 |
| t4.own | 16,639,323 | 0 | 191,977 | 0 |
| t4.own.default_sum | 16,639,323 | 0 | 191,977 | 0 |
| sapphire_rapids.cpu | 15,255,819 | 0 | 191,977 | 0 |
| cascade_lake.cpu | 15,255,819 | 0 | 191,977 | 0 |
| haswell.cpu | 15,255,819 | 0 | 191,977 | 0 |
| epyc_genoa.cpu | 15,255,819 | 0 | 191,977 | 0 |
| neoverse_n1.cpu | 15,255,819 | 0 | 191,977 | 0 |
| neoverse_v2.cpu | 15,255,819 | 196,001 | 191,977 | 21,437 |
| neoverse_v2.cpu.fpmath_strict | 14,796,316 | 197,414 | 191,993 | 21,564 |
| neoverse_v2.cpu.isa_asimd | 14,796,316 | 197,414 | 191,993 | 21,564 |
| neoverse_v2.cpu.no_onednn | 15,255,819 | 0 | 191,977 | 0 |
| neoverse_v2.cpu.torch2.10.0 | 14,796,316 | 185,564 | 191,993 | 21,330 |
| neoverse_v2.cpu.torch2.11.0 | 15,255,819 | 184,136 | 191,977 | 21,197 |
| neoverse_v2.cpu.torch2.12.0 | 15,255,819 | 0 | 191,977 | 0 |
| neoverse_v2.cpu.torch2.16.0 | 15,255,819 | 0 | 191,977 | 0 |
| neoverse_v2.cpu.torch2.6.0 | 14,796,316 | 197,414 | 191,993 | 21,564 |
| neoverse_v2.cpu.torch2.7.1 | 14,796,316 | 197,414 | 191,993 | 21,564 |
| neoverse_v2.cpu.torch2.8.0 | 14,796,316 | 197,414 | 191,993 | 21,564 |
| neoverse_v2.cpu.wide | 15,255,819 | 0 | 191,977 | 0 |

## Several tokens or programs in one call (outside the claim)

| run | calls tested | calls with wrong rows | which |
|---|---|---|---|
| l4.more_tokens | 28 | 0 |  |
| l4.more_tokens.default_sum | 28 | 6 | in_proj_qkv 3968 -> 8192, 512 tokens: 49,814 of 131,072; in_proj_a 3968 -> 32, 64 tokens: 194 of 512; in_proj_a 3968 -> 32, 64 programs: 203 of 512; in_proj_a 3968 -> 32, 512 tokens: 237 of 512; gate_proj 3968 -> 9216, 512 tokens: 58,581 of 147,456; down_proj 9216 -> 3968, 512 tokens: 33,151 of 63,488 |
| a100.more_tokens | 28 | 0 |  |
| a100.more_tokens.default_sum | 28 | 5 | gate_proj 3968 -> 9216, 2 tokens: 36,200 of 73,728; gate_proj 3968 -> 9216, 2 programs: 33,278 of 73,728; down_proj 9216 -> 3968, 64 tokens: 30,613 of 63,488; down_proj 9216 -> 3968, 64 programs: 29,413 of 63,488; down_proj 9216 -> 3968, 512 tokens: 27,413 of 63,488 |
| t4.more_tokens | 28 | 0 |  |
| t4.more_tokens.default_sum | 28 | 0 |  |
| sapphire_rapids.cpu.more_tokens | 28 | 0 |  |
| cascade_lake.cpu.more_tokens | 28 | 0 |  |
| haswell.cpu.more_tokens | 28 | 0 |  |
| epyc_genoa.cpu.more_tokens | 28 | 0 |  |
| neoverse_n1.cpu.more_tokens | 28 | 0 |  |
| neoverse_v2.cpu.more_tokens | 28 | 28 | in_proj_qkv 3968 -> 8192, 2 tokens: 32,399 of 65,536; in_proj_qkv 3968 -> 8192, 2 programs: 35,489 of 65,536; in_proj_qkv 3968 -> 8192, 8 tokens: 67,689 of 131,072; in_proj_qkv 3968 -> 8192, 8 programs: 64,608 of 131,072; in_proj_qkv 3968 -> 8192, 64 tokens: 66,707 of 131,072; in_proj_qkv 3968 -> 8192, 64 programs: 68,854 of 131,072 ... |
| neoverse_v2.cpu.no_onednn.more_tokens | 28 | 0 |  |
| neoverse_v2.cpu.torch2.16.0.more_tokens | 28 | 0 |  |

## Machines

| run | processor | software |
|---|---|---|
| l4.fla052 | NVIDIA L4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, flash-linear-attention 0.5.2 |
| l4.fla062 | NVIDIA L4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, flash-linear-attention 0.6.2 |
| l4.more_tokens | NVIDIA L4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07 |
| l4.more_tokens.default_sum | NVIDIA L4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, 16-bit reduction allowed (torch's default) |
| l4.own | NVIDIA L4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07 |
| l4.own.default_sum | NVIDIA L4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, 16-bit reduction allowed (torch's default) |
| a100.fla052 | NVIDIA A100-SXM4-40GB | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, flash-linear-attention 0.5.2 |
| a100.fla062 | NVIDIA A100-SXM4-40GB | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, flash-linear-attention 0.6.2 |
| a100.more_tokens | NVIDIA A100-SXM4-40GB | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07 |
| a100.more_tokens.default_sum | NVIDIA A100-SXM4-40GB | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, 16-bit reduction allowed (torch's default) |
| a100.own | NVIDIA A100-SXM4-40GB | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07 |
| a100.own.default_sum | NVIDIA A100-SXM4-40GB | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, 16-bit reduction allowed (torch's default) |
| t4.fla052 | Tesla T4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, flash-linear-attention 0.5.2 |
| t4.fla062 | Tesla T4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, flash-linear-attention 0.6.2 |
| t4.more_tokens | Tesla T4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07 |
| t4.more_tokens.default_sum | Tesla T4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, 16-bit reduction allowed (torch's default) |
| t4.own | Tesla T4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07 |
| t4.own.default_sum | Tesla T4 | torch 2.9.1+cu129, transformers 5.27.1, CUDA 12.9, driver 580.196.07, 16-bit reduction allowed (torch's default) |
| sapphire_rapids.cpu | Intel(R) Xeon(R) Platinum 8481C CPU @ 2.70GHz | torch 2.9.1+cpu, transformers 5.27.1, AVX512, 4 threads, oneDNN on |
| sapphire_rapids.cpu.more_tokens | Intel(R) Xeon(R) Platinum 8481C CPU @ 2.70GHz | torch 2.9.1+cpu, transformers 5.27.1, AVX512, 4 threads, oneDNN on |
| cascade_lake.cpu | Intel(R) Xeon(R) CPU @ 2.20GHz | torch 2.9.1+cu129, transformers 5.27.1, AVX512, 4 threads, oneDNN on |
| cascade_lake.cpu.more_tokens | Intel(R) Xeon(R) CPU @ 2.20GHz | torch 2.9.1+cu129, transformers 5.27.1, AVX512, 4 threads, oneDNN on |
| haswell.cpu | Intel(R) Xeon(R) CPU @ 2.30GHz | torch 2.9.1+cu129, transformers 5.27.1, AVX2, 4 threads, oneDNN on |
| haswell.cpu.more_tokens | Intel(R) Xeon(R) CPU @ 2.30GHz | torch 2.9.1+cu129, transformers 5.27.1, AVX2, 4 threads, oneDNN on |
| epyc_genoa.cpu | AMD EPYC 9B14 | torch 2.9.1+cpu, transformers 5.27.1, AVX512, 16 threads, oneDNN on |
| epyc_genoa.cpu.more_tokens | AMD EPYC 9B14 | torch 2.9.1+cpu, transformers 5.27.1, AVX512, 16 threads, oneDNN on |
| neoverse_n1.cpu | ARM / Neoverse-N1 | torch 2.9.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_n1.cpu.more_tokens | ARM / Neoverse-N1 | torch 2.9.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu | ARM / Neoverse-V2 | torch 2.9.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.fpmath_strict | ARM / Neoverse-V2 | torch 2.9.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.isa_asimd | ARM / Neoverse-V2 | torch 2.9.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.more_tokens | ARM / Neoverse-V2 | torch 2.9.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.no_onednn | ARM / Neoverse-V2 | torch 2.9.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN off |
| neoverse_v2.cpu.no_onednn.more_tokens | ARM / Neoverse-V2 | torch 2.9.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN off |
| neoverse_v2.cpu.torch2.10.0 | ARM / Neoverse-V2 | torch 2.10.0+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.torch2.11.0 | ARM / Neoverse-V2 | torch 2.11.0+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.torch2.12.0 | ARM / Neoverse-V2 | torch 2.12.0+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.torch2.16.0 | ARM / Neoverse-V2 | torch 2.16.0+cpu, transformers 5.27.1, SVE128, 8 threads, oneDNN on |
| neoverse_v2.cpu.torch2.16.0.more_tokens | ARM / Neoverse-V2 | torch 2.16.0+cpu, transformers 5.27.1, SVE128, 8 threads, oneDNN on |
| neoverse_v2.cpu.torch2.6.0 | ARM / Neoverse-V2 | torch 2.6.0+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.torch2.7.1 | ARM / Neoverse-V2 | torch 2.7.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.torch2.8.0 | ARM / Neoverse-V2 | torch 2.8.0+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |
| neoverse_v2.cpu.wide | ARM / Neoverse-V2 | torch 2.9.1+cpu, transformers 5.27.1, DEFAULT, 8 threads, oneDNN on |

programs: {"rules.py": "afa5a619d64fdada387918c864da8d01557694ccad61df66fd61a18971ec2c39", "common.py": "2aad7524a69c9230045410a1a9ade06427eba6e88bc0adbf73f1230364760ba0", "rowcheck.c": "9d99a760961a8d913b2751f46bf75960a03d661ec880df561c9ec2df6da09a10"}
