"""imitate.py [options of check_machine.py]: the same test on an imitation of the library fault of ARM Neoverse-V2 (PyTorch 2.6 to 2.11): a matrix product works through the columns in blocks of at most 680, and behind each
block the partial sum is stored as a 16-bit number.  The test has to end with VIOLATION OF TABLE 1: sum of products."""
import math
import sys

import torch
import torch.nn.functional as F

plain = F.linear


def blocks(x, W, bias=None):
    if W.dtype != torch.bfloat16 or W.shape[1] <= 680:
        return plain(x, W, bias)
    n = math.ceil(W.shape[1] / 680)
    k = math.ceil(W.shape[1] / n / 4) * 4
    s = None
    for c in range(0, W.shape[1], k):
        p = x[..., c:c + k].float() @ W[:, c:c + k].float().t()
        s = (p if s is None else s.float() + p).to(torch.bfloat16)
    return s


F.linear = torch.nn.functional.linear = blocks
import check_machine  # noqa: E402

sys.argv[0] = "check_machine.py"
check_machine.main()
