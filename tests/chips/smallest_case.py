"""One row with the weights 256, 1, -256 and the inputs 1: is the result 1?  With 1 to 64 input rows in one call, with and without oneDNN, and with the name of the kernel that oneDNN gives in its log.

    python smallest_case.py

On ARM Neoverse-V2 PyTorch up to 2.11 gives 0, and 2.12 and 2.13 give 0 for two rows and more: the sum is stored in 16 bits between two blocks of columns (results/arm/smallest_case.txt)."""
import os
import re
import subprocess
import sys

if len(sys.argv) > 1:
    import torch
    import torch.nn.functional as F
    if sys.argv[2] == "off":
        torch.backends.mkldnn.set_flags(False)
    T = int(sys.argv[1])
    for R, C, at in ((8, 681, (0, 340, 680)), (8192, 3968, (0, 1400, 3900))):
        w = torch.zeros(R, C, dtype=torch.bfloat16)
        w[:, at[0]], w[:, at[1]], w[:, at[2]] = 256, 1, -256
        for x in (torch.ones(T, C, dtype=torch.bfloat16), torch.ones(1, T, C, dtype=torch.bfloat16)):
            print("CASE", sorted(set(F.linear(x, w).float().flatten().tolist())))
    print("VERSION", torch.__version__)
else:
    for T in (1, 2, 3, 8, 64):
        for mode in ("on", "off"):
            o = subprocess.run([sys.executable, os.path.abspath(__file__), str(T), mode], capture_output=True, text=True, env={**os.environ, "ONEDNN_VERBOSE": "1"}).stdout
            kernel = sorted(set(re.findall(r"exec,cpu,matmul,([^,]+)", o)))
            print("PyTorch", *re.findall(r"VERSION (\S+)", o), " oneDNN", mode, *re.findall(r"oneDNN (v[\d.]+)", o)[:1], " input rows", T, " results", sorted(set(re.findall(r"CASE \[(.*)\]", o))), " kernel", *(kernel or ["-"]), flush=True)
