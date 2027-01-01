"""The matrix product of ARM Neoverse-V2 in PyTorch 2.6 to 2.11: a row is added in blocks of columns, and the running sum is stored in 16 bits behind every block.

    python blockwise.py smallest            the smallest case on this processor: 8 rows of C numbers, weights 256, 1, -256 in columns 0, C / 2, C - 1, all inputs 1 (add "off": oneDNN off)
    python blockwise.py compare             on this processor: stored weights times recorded inputs against the imitation and against the plain sum, and where the blocks end
    python blockwise.py units [OUT.txt]     the imitation alone, on any machine: how many gate rows come out wrong and how many units give another number

Needs ../../circuit/data/circuit.npz and ../data/recorded_inputs.npz for the last two."""
import os
import platform
import sys

import numpy as np
import torch
import torch.nn.functional as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
SHAPES = {"qkv": ("n1", 8192, 3968), "z": ("n1", 4096, 3968), "a": ("n1", 32, 3968), "b": ("n1", 32, 3968), "gate": ("n2", 9216, 3968), "up": ("n2", 9216, 3968),
          "out": ("out", 3968, 4096), "down": ("down", 3968, 9216)}


def size(columns):
    """length of a block: the row is cut into as few blocks of at most 680 columns as possible, their length rounded up to a multiple of 4"""
    n = -(-columns // 680)
    return -(-(-(-columns // n)) // 4) * 4


def blockwise(x, W):
    """x: inputs ... x C, W: R x C, both 32-bit copies of 16-bit numbers"""
    s = torch.zeros(())
    for a in range(0, W.shape[1], size(W.shape[1])):
        b = a + size(W.shape[1])
        s = (s + x[..., a:b] @ W[:, a:b].T).to(torch.bfloat16).float()
    return s


def load():
    from common import tensor
    z, inp = np.load(os.path.join(HERE, "..", "..", "circuit", "data", "circuit.npz")), np.load(os.path.join(HERE, "..", "data", "recorded_inputs.npz"))

    def weights(L, k):
        _, R, C = SHAPES[k]
        W = np.zeros((R, C), dtype=np.uint16)
        p, c, v = z[f"L{L}.{k}.ptr"], z[f"L{L}.{k}.col"], z[f"L{L}.{k}.val"]
        W[np.repeat(np.arange(R), np.diff(p)), c] = v
        return tensor(W, "cpu")
    return weights, lambda L, k: tensor(inp[f"L{L}.{SHAPES[k][0]}"], "cpu")


def smallest():
    off = "off" in sys.argv[2:]
    if off:
        torch.backends.mkldnn.set_flags(False)

    def f(C, R=8):
        W = torch.zeros(R, C, dtype=torch.bfloat16)
        W[:, 0], W[:, C // 2], W[:, C - 1] = 256.0, 1.0, -256.0
        return sorted(set(F.linear(torch.ones(1, 1, C, dtype=torch.bfloat16), W)[0, 0].tolist()))
    env = {k: v for k, v in os.environ.items() if k.startswith(("ONEDNN", "DNNL"))}
    print(f"{platform.machine()}, PyTorch {torch.__version__}, oneDNN {'off' if off else 'on'}, {env or 'no variable set'}; the sum is 1, the results are:", {C: f(C) for C in (680, 681, 2048, 3968, 4096, 9216)})


def compare():
    for C in (3968, 4096, 9216):
        W = torch.zeros(C, C, dtype=torch.bfloat16)
        W[:, 0], W[:, C - 1] = 256.0, -256.0
        i = torch.arange(1, C - 1)
        W[i, i] = 1.0
        lost = torch.nonzero(F.linear(torch.ones(1, 1, C, dtype=torch.bfloat16), W)[0, 0][1:C - 1] != 1).flatten() + 1
        print(f"{C} columns: " + (f"a 1 between 256 and -256 is lost up to column {int(lost.max())}" if len(lost) else "no 1 is lost") + f"; by the formula the last block begins at {(C - 1) // size(C) * size(C)}")
    weights, inputs = load()
    for k in SHAPES:
        n = imit = plain = 0
        for L in range(11):
            W = weights(L, k)
            for x in inputs(L, k):
                y = F.linear(x[None, None], W)[0, 0].float()
                n += len(y)
                imit += int((y != blockwise(x.float(), W.float())).sum())
                plain += int((y != (W.double() @ x.double()).float().to(torch.bfloat16).float()).sum())
        print(f"{k}: {n} rows, {imit} differ from the imitation, {plain} differ from the plain sum", flush=True)


def units():
    weights, inputs = load()
    rows = wrong = opens = closes = other = 0
    some = []
    for L in range(11):
        W, X = weights(L, "gate"), inputs(L, "gate")
        y = torch.cat([blockwise(X[a:a + 27].float(), W.float()) for a in range(0, len(X), 27)])
        t = (X.double() @ W.double().T).float().to(torch.bfloat16).float()
        rows, wrong = rows + t.numel(), wrong + int((y != t).sum())
        right, is_ = t.clamp(min=0), y.clamp(min=0)
        d = right != is_
        opens, closes, other = opens + int((d & (right == 0)).sum()), closes + int((d & (is_ == 0)).sum()), other + int((d & (right != 0) & (is_ != 0)).sum())
        for i, r in torch.nonzero(d).tolist():
            some.append((L, r, i, t[i, r].item(), y[i, r].item()))
    text = [f"imitation, {len(X)} recorded positions, 11 layers", f"gate rows\t{rows}", f"rows with a wrong result\t{wrong}", f"units that give another number\t{opens + closes + other}",
            f"  open with another number\t{other}", f"  open that should stay closed\t{opens}", f"  closed that should open\t{closes}", "", "layer\tunit\trecorded position\tright gate\tgate"]
    text += ["\t".join(f"{v:g}" for v in s) for s in some]
    if len(sys.argv) > 2:
        open(sys.argv[2], "w").write("\n".join(text) + "\n")
    print("\n".join(text[:7]))


if __name__ == "__main__":
    if sys.argv[1:2] not in (["smallest"], ["compare"], ["units"]):
        sys.exit(__doc__)
    torch.set_grad_enabled(False)
    {"smallest": smallest, "compare": compare, "units": units}[sys.argv[1]]()
