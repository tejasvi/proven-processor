"""The smallest case, without any model: one row of a state, overwritten and then read inside one call of the prefill kernel.

    python prefill_min.py            # uses flash-linear-attention if it can be imported, else the library's own PyTorch kernel

State row 0 holds (2^24, 2^24, 128, 0, ...).  Token 1 writes (2^24, 2^24, 0, 0, ...) into row 0, token 2 reads row 0.  The third number read must be 0."""
import importlib.util

import torch
from transformers.models.qwen3_5.modeling_qwen3_5 import torch_chunk_gated_delta_rule as prefill

dev, D = "cuda", 128
have = importlib.util.find_spec("fla") is not None
if have:
    import fla
    print("flash-linear-attention", fla.__version__)
else:
    print("the library's own kernel")
S = torch.zeros(1, 1, D, D, device=dev)
S[0, 0, 0, :3] = torch.tensor([2.0**24, 2.0**24, 128.0])
q, k, v = (torch.zeros(1, 2, 1, D, dtype=torch.bfloat16, device=dev) for _ in range(3))
k[0, 0, 0, 0] = 128                      # token 1: the key marks row 0
v[0, 0, 0, :2] = 2.0**24                 #          the new row: the constant columns, and 0 where 128 stood
q[0, 1, 0, 0] = 128                      # token 2: the query marks row 0
g, beta = torch.zeros(1, 2, 1, device=dev), torch.ones(1, 2, 1, dtype=torch.bfloat16, device=dev)
for turn in range(2):                    # (twice: the first call of a compiled kernel also tunes it)
    o, S2 = prefill(q, k, v, g=g, beta=beta, initial_state=S.clone(), output_final_state=True, use_qk_l2norm_in_kernel=True)
print("read by token 2, columns 0 to 3:", o[0, 1, 0, :4].float().tolist())
print("state afterwards, columns 0 to 3:", S2[0, 0, 0, :4].float().tolist())
print("third column is 0:", bool(o[0, 1, 0, 2] == 0))
