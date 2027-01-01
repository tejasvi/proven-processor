"""The exact circuit alone, fed with the emulator's records: which units and heads do these programs reach?

    python explore.py CIRCUIT_DIR MODEL_DIR PROGRAMS.jsonl OUT.npz [--jobs N]

No model takes part.  The circuit must predict every token of the records; the coverage counts are kept."""
import argparse
import json
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np  # noqa: E402

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "circuit"))
from exact import Circuit, Exact, ExactError, NL, NU  # noqa: E402
from stfile import Checkpoint  # noqa: E402

import rvhost as R  # noqa: E402
from compare import Head, printable_ids  # noqa: E402
from run_common import CLOSE, expected_ids, states_of  # noqa: E402


def one(p, circuit, emb, head, printable):
    ids, cpu = expected_ids(p, printable, p["max_tokens"])
    ids = np.array(ids)
    pre = len(p.get("prefix", [CLOSE]))
    m = Exact(circuit)
    m.reset()
    out = [m.run(emb[ids[:pre]])[:, NL - 1]]
    m.set_states(states_of(p))
    try:
        for b in range(pre, len(ids), 256):
            out.append(m.run(emb[ids[b:b + 256]])[:, NL - 1])
    except ExactError as e:
        return p, len(ids), None, str(e), None
    tok = head.token(np.concatenate(out))
    first = pre + len(p.get("after", []))           # from here on the circuit owns the next token (and at the closing tag before it)
    bad = np.nonzero(tok[first - 1:-1] != ids[first:])[0]
    s = m.stats()
    cov = {k: np.ctypeslib.as_array(getattr(s, k)).copy() for k in ("n_open", "n_write", "n_read", "n_empty", "n_half", "n_clear", "n_col", "n_q", "n_k",
                                                                   "n_wide", "n_twohot", "n_rounded", "n_bent")}
    note = None
    if len(bad):
        i = first + int(bad[0])
        note = f"wrong prediction at {i}: circuit {int(tok[i - 1])} {R.name(int(tok[i - 1]) - R.TOK0)}, emulator {R.name(int(ids[i]) - R.TOK0)}"
    return p, len(ids), cov, note, cpu.count


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("circuit")
    ap.add_argument("model")
    ap.add_argument("programs")
    ap.add_argument("out")
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    circuit = Circuit(os.path.join(a.circuit, "circuit.npz"))
    ck = Checkpoint(a.model)
    emb, head, printable = ck.raw("model.embed_tokens.weight"), Head(ck, circuit.norm), printable_ids(a.model)
    progs = [json.loads(x) for x in open(a.programs)]
    t, total, cov, counts, bad = time.time(), 0, {}, {}, 0
    each, names = [], []
    with ThreadPoolExecutor(a.jobs) as ex:
        for p, n, c, note, cnt in ex.map(lambda q: one(q, circuit, emb, head, printable), progs):
            total += n
            if note:
                bad += 1
                print(p["name"], note, flush=True)
            if c is None:
                continue
            for k, v in c.items():
                cov[k] = cov.get(k, 0) + v
            each.append(np.packbits(c["n_open"] > 0))
            names.append((p["name"], n))
            for k, v in cnt.items():
                counts[k] = counts.get(k, 0) + v
    np.savez_compressed(a.out, unit=circuit.unit, vh_live=circuit.vh_live, each=np.stack(each), names=np.array([x[0] for x in names]),
                        sizes=np.array([x[1] for x in names]), **cov)
    un = circuit.unit & (cov["n_open"] == 0)
    print(f"{len(progs)} programs, {total} positions, {time.time() - t:.1f} s, programs with a problem {bad}, units never open {int(un.sum())} of "
          f"{int(circuit.unit.sum())} (by layer {un.sum(1).tolist()})")
    print("instructions", dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
