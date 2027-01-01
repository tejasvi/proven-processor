"""Does the comparison see an error?  Changes one thing at a time and counts the differences.

    python control.py CIRCUIT_DIR MODEL_DIR PROGRAMS.jsonl RUN_DIR NAME

(1) one non-zero weight of the circuit gets the other sign (a weight of a unit, a head, an output row, chosen at random, 20 times);
(2) one kept number of the model gets another last bit;  (3) one bit of the initial memory differs."""
import json
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np  # noqa: E402

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "circuit"))
from exact import Circuit, Exact, ExactError, KINDS, NL  # noqa: E402
from stfile import Checkpoint, bf16_parts  # noqa: E402

from run_common import CLOSE, states_of  # noqa: E402

cdir, model, progs, run, name = sys.argv[1:6]
p = next(q for q in map(json.loads, open(progs)) if q["name"] == name)
ids = np.load(os.path.join(run, name + ".npz"))["ids"]
real = np.load(os.path.join(run, name + ".resid.npy"))
emb = Checkpoint(model).raw("model.embed_tokens.weight")
pre = len(p.get("prefix", [CLOSE]))
rng = np.random.default_rng(1)


def differences(circuit, states, real):
    m = Exact(circuit)
    m.reset()
    x = m.run(emb[ids[:pre]], strict=False)
    err = getattr(m, "error", None)
    if err is None:
        m.set_states(states)
        x = np.concatenate([x, m.run(emb[ids[pre:]], strict=False)])
        err = getattr(m, "error", None)
    return int((x != real[:len(x)]).sum()), err, m


c = Circuit(os.path.join(cdir, "circuit.npz"))
st = states_of(p)
n, err, m = differences(c, st, real)
print("unchanged:", n, "differences", err)
opened = np.ctypeslib.as_array(m.stats().n_open).copy()
seen = tried = stopped = 0
for t in range(20):
    L = int(rng.integers(0, NL))
    k = KINDS[int(rng.choice([5, 6, 7]))] if t % 2 else KINDS[int(rng.integers(0, 8))]
    i = KINDS.index(k)
    ptr, col, wm, we = c.mats[L][i]
    if not len(col):
        continue
    if k in ("gate", "up", "down"):                       # a weight of a unit that is open somewhere in this run
        row = np.repeat(np.arange(len(ptr) - 1), np.diff(ptr))
        use = np.nonzero(opened[L][row if k != "down" else col] > 0)[0]
        j = int(rng.choice(use))
    else:
        j = int(rng.integers(0, len(col)))
    c2 = Circuit(os.path.join(cdir, "circuit.npz"))
    c2.mats[L][i][2][j] *= -1
    c2.proto = c2.lib.ex_new()
    c2.attach(c2.proto)
    n, err, _ = differences(c2, st, real)
    tried += 1
    seen += n > 0
    stopped += n == 0 and err is not None
    print(f"layer {L} {k} number {j}: {n} differences" + (f", stopped: {err}" if err else ""))
print(f"sign changes: {tried}, seen as differences {seen}, stopped by a range check before any difference {stopped}, without effect in this run {tried - seen - stopped}")
r2 = real.copy()
i = tuple(int(rng.integers(0, s)) for s in r2.shape)
r2[i] ^= 1
print("one bit of the kept numbers changed:", differences(c, st, r2)[0], "difference")
S = {k: v.copy() for k, v in st.items()}
S[4][0, 5, 2] ^= 128
print("bit 0 of register x5 changed at one of the three read ports:", differences(c, S, real)[0], "differences")
