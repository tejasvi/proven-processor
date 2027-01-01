# Every operation of one token, with format and rounding (written before I read the project's own)

Source: `modeling_qwen3_5.py` of transformers 5.27.1 (sha256 b80d2f47...), eager mode, one token, one sequence, with a cache. Formats: B = 16-bit (bfloat16), F = 32-bit. `r16`: a 32-bit number rounded to
16 bits. `op32`: one operation on two stored 32-bit numbers, rounded once. `sum32`: many terms added in 32 bits in the library's own order. `f32`: a library function in 32 bits that is not rounded correctly in general.
What PyTorch's kernels do inside an operator is from my memory of its source; the places marked (*) are those where two libraries do different things.

**0. Embedding.** Row of a table, B. No rounding.

**1. Norm in front of a part** (`Qwen3_5RMSNorm`, N = 3,968)
| step | format | roundings |
|---|---|---|
| x to 32 bits | B to F | none |
| square of each number | F | op32 (here exact: 8 x 8 bits) |
| mean | F | sum32 of N terms; then (*) processor: one division by N; graphics card: product with the number 1/N, which is itself rounded (N = 3,968 is no power of two), so two roundings |
| + epsilon | F | epsilon is the 32-bit number next to 1e-6 (9.99999997e-7), then op32 |
| inverse root | F | f32: (*) processor: root, then 1 / root, two op32; graphics card: one function with an error of up to 2 units in the last place |
| x times factor | F | op32 |
| 1 + weight | F | op32 (weight 0 in the 22 norms of the eleven layers: exactly 1) |
| times gain | F | op32 |
| back to 16 bits | F to B | r16 |

**2. Rows** (query, key, value; gate z; write b; decay a; later up, gate, down, out; at the end the scores): all inputs B, result B. Products of two 16-bit numbers are exact in 32 bits (16 bits), as long as they stay in the
range. sum32 over up to 3,968, 4,096 or 9,216 terms, then r16. (*) Order, blocks, several products added at once, rounding to odd (ARM dot products, error up to one unit, not half), small numbers set to 0 (dot products of
Intel, AMD and ARM), and partial sums in 16 bits where a library does that.

**3. Convolution** (`causal_conv1d_update`): memory of three rows in B, without change; for each channel a sum of 4 products, sum32, r16. Then SiLU from B to B: -x; exp, f32; 1 + e, op32; x / d, op32; r16.
For x at most -128 the exponential is infinite (above 88.7), 1 + inf = inf, x / inf = -0: an infinite number inside the function, and a result with a minus sign.

**4. Write gate** `b.sigmoid()`, B to B: -b; exp, f32; 1 + e, op32; 1 / d, op32; r16. Infinite inside for b at most -128.

**5. Decay** g = -(A_log in F).exp() * softplus(a in F + dt_bias): exp of 0, f32; a + dt_bias, op32; softplus: above the threshold 20 the argument itself, else exp, f32, and log1p, f32, (and a division by beta = 1); product, op32.

**6. Recurrent step** (`torch_recurrent_gated_delta_rule`), everything in F; query, key, value, beta come as B
| step | roundings |
|---|---|
| query and key: squares | op32 (exact) |
| sum over 128 | sum32 |
| + 1e-6 (32-bit number) | op32 |
| inverse root | f32 (*) as in the norm |
| vector times it | op32 each |
| query / sqrt(128) | (*) processor: op32, one division by the 32-bit number next to the root; graphics card: product with the 32-bit number next to 1 / (that number), so three roundings in all |
| decay: exp(g) | f32; exactly 1 at -0; about 1/2; 0 by underflow at -128 |
| state times decay | op32, 16,384 numbers for each of 32 heads |
| what the key reads: products state x key, sum over 128 rows | op32 each, then sum32 |
| value minus that | op32 |
| times beta | op32 |
| key times that, outer product | op32 |
| state plus that | op32: **two roundings, product and sum**; one if a kernel fuses them |
| products state x query, sum over 128 rows | op32 each, then sum32 |
| result to 16 bits | r16. The state stays in F |

**7. Norm of a head** (`Qwen3_5RMSNormGated`, 128 numbers): to F; squares op32; mean: sum32, then / 128 (exact either way); + epsilon op32; inverse root f32; product op32; **r16**; times weight, B x B: product in F, r16 (weight 1);
SiLU of the gate in F, **result in F, not rounded to 16 bits**; product op32; r16.

**8. Output rows** as 2 (4,096 terms). **Sum with the stream**: B + B: op32, then r16, so rounded twice.

**9. Feed-forward**: norm as 1; gate rows and up rows as 2; SiLU B to B as 3; product of two 16-bit numbers: op32 (exact), r16; down rows as 2 (9,216 terms); sum with the stream as 8.

**10. The 32 original layers.** Recurrent ones as above with their own weights. Full attention: gate numbers from the query rows; sigmoid(gate) in B, 0 at the processor's tokens; product with whatever the attention gives, which must be
finite; output rows.

**11. Last norm** as 1, with gains 1 + weight. **Scores**: 478,656 rows as 2, B.

**12. Choice** (`generate`): scores to F; greedy: largest. Else scores / temperature: (*) processor: one division; graphics card: product with the rounded 1 / temperature. Softmax in F: greatest entry; difference, op32; exp, f32;
sum32 over all tokens; division, op32. Drawing: exponential random numbers (card) or a running sum in 64 bits (processor); a token with probability 0 must not be drawn.

**What a model in rational numbers cannot see:** -0, infinite numbers inside SiLU and sigmoid, underflow (used on purpose at three places: exp(-110), exp(-128), exp of score differences), and the range.
