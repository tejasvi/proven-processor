"""Run the exact circuit on the tokens that the model produced and compare every number.

    python compare.py CIRCUIT_DIR MODEL_DIR PROGRAMS.jsonl RUN_DIR [--jobs N] [--out FILE]

For every program: the exact interpreter starts from the same states, reads the same tokens (their rows of the embedding table), and its
1,408 machine columns after each of the 11 layers are compared with the model's bit patterns; the token that its code columns spell is
compared with the model's next token, with the winner of the output head on the model's residual and, for full runs, with the winner of
all 43 layers; the token sequence is compared with the records of our own RV32IM + Zba emulator.
"""
import argparse
import json
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np  # noqa: E402

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "circuit"))
from exact import Circuit, Exact, ExactError, NL, NU, NV, H, OFF  # noqa: E402
from stfile import Checkpoint, bf16_value  # noqa: E402

import rvhost as R  # noqa: E402
from run_common import CLOSE, emulator, states_of  # noqa: E402


class Head:
    """The output head on the machine's code, exactly: the row of the table whose code has the same signs."""

    def __init__(self, ck, norm):
        gain = 1 + bf16_value(norm)
        cols = np.nonzero(gain[OFF:])[0] + OFF
        self.code = cols[gain[cols] == 1 + 2.0**20]
        self.tau = cols[gain[cols] != 1 + 2.0**20]
        assert len(self.code) == 21 and len(self.tau) == 1
        emb = ck.raw("model.embed_tokens.weight")
        rows = np.concatenate([np.asarray(emb[a:a + 65536])[:, self.code] for a in range(0, len(emb), 65536)])
        has = (rows & 0x7FFF).any(1)
        assert set(np.unique(rows[has])) == {0x4300, 0xC300} and not (rows[~has] & 0x7FFF).any()   # +128 and -128
        self.n = int(has.sum())
        key = ((rows >> 15 ^ 1).astype(np.int64) << np.arange(21)).sum(1)
        ids = np.nonzero(has)[0]
        self.table = np.full(1 << 21, -1, dtype=np.int64)
        assert len(np.unique(key[ids])) == len(ids)
        self.table[key[ids]] = ids

    def token(self, last):
        """last: n x 1408 patterns after layer 11.  -1 where the code columns are 0 (the text model speaks)."""
        c = last[:, self.code - OFF]
        on = (c & 0x7FFF) != 0
        some, all_ = on.any(1), on.all(1)
        if (some & ~all_).any():
            raise ArithmeticError("a code with zeros")
        if all_.any() and not np.isin(c[all_], (0x3580, 0xB580)).all():       # +2^-20 and -2^-20
            raise ArithmeticError("a code that is not +-2^-20")
        k = ((c >> 15 ^ 1).astype(np.int64) << np.arange(21)).sum(1)
        return np.where(all_, self.table[k], -1)


def printable_ids(model_dir):
    return json.load(open(os.path.join(model_dir, "chipformer.json")))["printable"]


def one(p, a, circuit, emb, head, printable):
    f = os.path.join(a.run, p["name"])
    z = np.load(f + ".npz")
    ids, real = z["ids"], np.load(f + ".resid.npy", mmap_mode="r")
    pre = len(p.get("prefix", [CLOSE]))
    m = Exact(circuit)
    m.reset()
    r = {"name": p["name"], "positions": len(ids), "error": None}
    t = time.time()
    diff = 0
    nneg = 0
    per_layer = np.zeros(NL, dtype=np.int64)
    first = None
    last = []
    try:
        for a0 in ([0, pre] if pre else [0]):
            end = pre if a0 == 0 and pre else len(ids)
            if a0 == pre:
                m.set_states(states_of(p))
            for b in range(a0, end, 512):
                e = min(end, b + 512)
                x = m.run(emb[ids[b:e]])
                y = np.array(real[b:e])
                nneg += int((y == 0x8000).sum())
                y[y == 0x8000] = 0
                d = x != y
                if d.any():
                    diff += int(d.sum())
                    per_layer += d.sum((0, 2))
                    if first is None:
                        i = tuple(int(v) for v in np.argwhere(d)[0])
                        first = {"position": b + i[0], "layer": i[1], "column": i[2] + OFF, "circuit": hex(int(x[i])), "model": hex(int(y[i]))}
                last.append(x[:, NL - 1].copy())
    except ExactError as err:
        r["error"] = str(err)
        r["positions_done"] = sum(map(len, last))
        r["stats"] = None
        return r
    tok = head.token(np.concatenate(last))
    r.update(differences=diff, first=first, per_layer=per_layer.tolist(), minus_zero=nneg, compared=int(real.size))
    nxt = ids[1:]
    free = np.ones(len(nxt), dtype=bool)                     # positions whose next token the model chose itself
    free[pre - 1:pre - 1 + len(p.get("after", []))] = False  # (the forced text)
    r["token_differences"] = int((tok[:-1] != nxt)[free].sum())
    r["generated"] = int(free.sum())
    own = tok >= 0
    r["head_differences"] = int((tok[own] != z["head"][own]).sum())
    r["owned"] = int(own.sum())
    r["win_differences"] = int((tok[own] != z["win"][own]).sum()) if len(z["win"]) else None
    # the trace against our own emulator
    forced = p.get("after", [])
    cpu = emulator(p, printable)
    want = list(forced) + [x[1] if isinstance(x, tuple) else R.TOK0 + x for x in cpu.run(len(ids) - pre + 40)]
    got = ids[pre:].tolist()
    k = next((i for i, (u, v) in enumerate(zip(got, want)) if u != v), None)
    r["trace"] = "equal" if k is None else {"position": pre + k, "model": R.name(got[k] - R.TOK0), "emulator": R.name(want[k] - R.TOK0)}
    r["steps"], r["fault"], r["halted"], r["counts"], r["edge"] = cpu.steps, cpu.fault, cpu.halted, cpu.count, cpu.edge
    r["seconds"] = round(time.time() - t, 2)
    s = m.stats()
    r["_open"] = np.ctypeslib.as_array(s.n_open).copy()
    r["_heads"] = {k: np.ctypeslib.as_array(getattr(s, k)).copy() for k in ("n_write", "n_read", "n_empty", "n_half", "n_clear", "n_col", "n_q",
                                                                           "n_k", "n_wide", "n_twohot", "n_rounded", "n_bent")}
    r["_range"] = {"min_open": s.min_open, "max_closed": s.max_closed, "max_square": s.max_square, "max_data": s.max_data,
                   "max_abs": np.ctypeslib.as_array(s.max_abs).copy()}
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("circuit")
    ap.add_argument("model")
    ap.add_argument("programs")
    ap.add_argument("run")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    circuit = Circuit(os.path.join(a.circuit, "circuit.npz"))
    ck = Checkpoint(a.model)
    emb = ck.raw("model.embed_tokens.weight")
    head = Head(ck, circuit.norm)
    printable = printable_ids(a.model)
    progs = [json.loads(x) for x in open(a.programs)]
    progs = [p for p in progs if os.path.exists(os.path.join(a.run, p["name"] + ".npz"))]
    t = time.time()
    n_open, heads, rng = np.zeros((NL, NU), dtype=np.int64), {}, {}
    tot = {"programs": 0, "positions": 0, "compared": 0, "differences": 0, "token_differences": 0, "head_differences": 0, "win_differences": 0,
           "trace_differences": 0, "errors": 0, "minus_zero": 0, "steps": 0, "owned": 0}
    counts = {}
    out = open(a.out or os.path.join(a.run, "compare.jsonl"), "w")
    with ThreadPoolExecutor(a.jobs) as ex:
        for r in ex.map(lambda p: one(p, a, circuit, emb, head, printable), progs):
            tot["programs"] += 1
            tot["positions"] += r["positions"]
            if r["error"]:
                tot["errors"] += 1
                print(r["name"], "ERROR", r["error"], flush=True)
                out.write(json.dumps({k: v for k, v in r.items() if k[0] != "_"}) + "\n")
                continue
            for k in ("compared", "differences", "token_differences", "head_differences", "minus_zero", "steps", "owned"):
                tot[k] += r[k]
            tot["win_differences"] += r["win_differences"] or 0
            tot["trace_differences"] += r["trace"] != "equal"
            n_open += r["_open"]
            for k, v in r["_heads"].items():
                heads[k] = heads.get(k, 0) + v
            for k, v in r["_range"].items():
                f = min if k == "min_open" else (np.maximum if k == "max_abs" else max)
                rng[k] = v if k not in rng else f(rng[k], v)
            for k, v in r["counts"].items():
                counts[k] = counts.get(k, 0) + v
            if r["differences"] or r["token_differences"] or r["head_differences"] or r["win_differences"] or r["trace"] != "equal":
                print(json.dumps({k: v for k, v in r.items() if k[0] != "_" and k != "counts"}), flush=True)
            out.write(json.dumps({k: v for k, v in r.items() if k[0] != "_"}) + "\n")
    out.close()
    tot["seconds"] = round(time.time() - t, 1)
    tot["units"] = int(circuit.unit.sum())
    tot["units_never_open"] = int((circuit.unit & (n_open == 0)).sum())
    tot["counts"] = dict(sorted(counts.items()))
    tot["range"] = {k: (v.tolist() if hasattr(v, "tolist") else v) for k, v in rng.items()}
    base = (a.out or os.path.join(a.run, "compare.jsonl")).rsplit(".", 1)[0]
    np.savez_compressed(base + ".coverage.npz", n_open=n_open, unit=circuit.unit, vh_live=circuit.vh_live, **heads)
    json.dump(tot, open(base + ".total.json", "w"), indent=1)
    print(json.dumps({k: v for k, v in tot.items() if k not in ("range", "counts")}))


if __name__ == "__main__":
    main()
