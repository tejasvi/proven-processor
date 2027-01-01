# Every operation of the layer code, and the line that stands for it

Code: transformers 5.27.1, `models/qwen3_5/modeling_qwen3_5.py` (sha256 b80d2f47135677c64482d49fd6d580bfc94ce3b4a64871bae955dea6d94f8be5), one token at a time with a cache (`seq_len == 1`), weights in bfloat16, PyTorch's own functions
(no kernel package). "16" and "32" are the number formats of the results. Lean: the definitions are in `src/Chip/LibRun.lean`, `LibStep.lean`, `LibNorm.lean` and `LibSampler.lean`; a name with a point is a field of a structure.

## One machine layer (11 of them), in the order in which it runs

| # | operation in the code | result | in Lean |
|---|---|---|---|
| 1 | `embed_tokens(input_ids)` | 16 | `LibAt.emb`: a stored row |
| 2 | `input_layernorm`: `x.float()`, `x.pow(2).mean(-1) + eps`, `rsqrt`, product with x, product with `1.0 + weight.float()` (weight 0), `type_as(x)` | 16 | `AttLines.norm`: `LibNorm`; its lines: `FactorLines.sum`, `inv`, `mean`, `eps`, `add`, `root`, `EntryLines.scale`, `gain`, `prod`, `out` |
| 3 | `apply_mask_to_padding_states`: for one unpadded sequence there is no mask, or a product of every number with 1 | 16 | changes nothing |
| 4 | `in_proj_qkv`, `in_proj_z`, `in_proj_b`, `in_proj_a` | 16 | `LibHead.now`; `ValueLines.gate`, `write`, `decay`: `LibLin` |
| 5 | `causal_conv1d_update`: the numbers of the three positions before and the new one (the cache keeps four, the oldest is not used), `F.conv1d` (depth-wise, 4 weights) | 16 | `LibChan`: `LibRow` of four products |
| 6 | SiLU behind the convolution | 16 | `LibChan`: `L.silu16` |
| 7 | `beta = b.sigmoid()` | 16 | `StepLines.gate`: `L.sigm b` |
| 8 | `g = -exp(A_log) * softplus(a.float() + dt_bias)`, `exp(g)` (A_log 0, dt_bias -110) | 32 | `StepLines.shift`, `rate`; `L.exp g` in `StepLines.decay` |
| 9 | `l2norm` of query and key, `query / sqrt(128)` | 32 | `StepLines.query`, `key`: `LibUnit`; `StepLines.root` |
| 10 | state times decay; `kv_mem` = sum over rows; `delta = (v - kv_mem) * beta`; state + key * delta | 32 | `StepLines.decay`, `mem`, `diff`, `gate`, `write` |
| 11 | sum over rows of state times query; `.to(bfloat16)` | 16 | `StepLines.read` |
| 12 | `Qwen3_5RMSNormGated`: to 32 bits, mean of squares, `rsqrt`, product, `.to(bfloat16)`, product with weight 1 | 16 | `ValueLines.norm`: `LibNormIn`; its lines: `FactorLines`, `InnerLines.scale`, `short`, `weight` |
| 13 | product with `silu(gate.to(float32))`, `.to(bfloat16)` | 16 | `ValueLines.gated`: `L.silu` |
| 14 | `out_proj` | 16 | `AttLines.out` |
| 15 | `residual + hidden_states` | 16 | `AttLines.sum` |
| 16 | `post_attention_layernorm` | 16 | `FFLines.norm`: `LibNorm`, as 2 |
| 17 | `gate_proj`, `up_proj` | 16 | `UnitLines.gate`, `up` |
| 18 | SiLU of the gate | 16 | `UnitLines.prod`: `L.silu16` |
| 19 | product of the two | 16 | `UnitLines.prod` |
| 20 | `down_proj` | 16 | `FFLines.down` |
| 21 | `residual + hidden_states` | 16 | `FFLines.sum` |

## Behind the machine

| # | operation in the code | in Lean |
|---|---|---|
| 22 | 24 recurrent and 8 full attention layers: norm with gains, gate rows, SiLU or sigmoid of the gate, product with what the layer reads, output rows, sum with the stream, second norm, feed-forward part, sum with the stream | `LibGoes`: `norm1`, `gates`, `gated`, `out`, `sum1`, `norm2`, `ffGate`, `ffUp`, `prod`, `down`, `sum2`. What a layer reads from its state or its keys and values: any finite number (`LibGoes.finite`) |
| 23 | last norm | `LibScores`: `LibNormG` |
| 24 | `lm_head` (the embedding table) | `LibScores`: `LibRow` |
| 25 | `logits.to(float32)`, division by the temperature, top-k, top-p, softmax, draw; or argmax | `LibRuns.next`: `CanTake`; the lines of the softmax: `ArgLines.inv`, `divided`, `top`, `diff`, the exponential and `LibShare` in `LibSampler` |

Each of these is one of five kinds: a sum of products in 32 bits, in any order, rounded to 16 bits (`LibRow`); a single addition, product or division in 32 bits, rounded to the nearest number (`Lim Ieee32`); a sum that stays in 32 bits
(`Sum32`); a rounding to 16 bits (`Round16`); a function of one number (`Lib`).

Columns: the code numbers the 2,560 original columns first and the 1,408 machine columns behind them; in Lean the machine columns of the eleven layers are numbered first (`mix`; `withText` where the original ones are 0).
No stored number of these layers reads or writes the original columns; only the norms see them. They are 0 at every token of the machine, and at a word of the language model they hold the word's own numbers.
