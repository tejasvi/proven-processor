"""Search for operands that open units of the arithmetic layers (a help for choosing programs; no part of any comparison).

    python probe.py CIRCUIT_DIR EMB.npz OUT.json [--jobs N] [--rounds R]

For every arithmetic instruction the residual stream in front of the feed-forward part of layer 4 is taken from a real step of the exact
circuit; then the register bits (and, inside a division, the quotient digits so far) are replaced by candidates and the feed-forward
parts of layers 4 to 10 are run on them.  Candidates: random values, values with long carries, exact multiples, and changes of the best
candidate of units that are not open yet.  OUT.json: for each unit that was opened here one (instruction, a, b)."""
import argparse
import ctypes as C
import json
import os
import random
import re
import sys
import time
from concurrent.futures import ThreadPoolExecutor

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np  # noqa: E402

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "runs"))
from exact import Circuit, Exact, H, NL, NU, _ptr  # noqa: E402

import rvhost as R  # noqa: E402

M32 = R.M32
OPS = list(R.R_OPS.values()) + ["beq", "bne", "blt", "bge", "bltu", "bgeu"]
DIV = ("div", "divu", "rem", "remu")


def columns(path):
    col = {}
    for line in open(path).read().split("\n")[1:]:
        if line:
            c, names = line.split("\t")
            for nm in names.split(", "):
                n, lv = nm.rsplit("@", 1)
                col[n] = (int(c), int(lv))
    get = lambda pre, n: [col[f"{pre}[{i}]"][0] for i in range(n)]
    return get("x.rs1", 32) + get("x.rs2", 32) + get("quo", 32)


def bits32(v):
    return (np.asarray(v, dtype=np.uint64)[:, None] >> np.arange(32, dtype=np.uint64) & np.uint64(1)).astype(np.uint8)


def absval(op, a, b):
    s = op in ("div", "rem")
    ua = np.where(s & (a >> 31 == 1), (-a) & M32, a)
    ub = np.where(s & (b >> 31 == 1), (-b) & M32, b)
    return ua, ub


def quotient_so_far(op, a, b, k):
    """The quotient's hexadecimal digits before digit k, as a number (k = 8: all of them)."""
    ua, ub = absval(op, a, b)
    q = np.where(ub == 0, M32, ua // np.maximum(ub, 1))
    return q >> 4 * (8 - k) if k < 8 else q


def randoms(g, op, n):
    """n operand pairs of many kinds."""
    r32 = lambda: g.integers(0, 1 << 32, n, dtype=np.int64)
    a, b = r32(), r32()
    kind = g.integers(0, 12, n)
    dig = lambda p: sum(np.where(g.random(n) < p, g.integers(0, 16, n), g.choice([0, 15], n)) << 4 * i for i in range(8))
    sh = g.integers(0, 32, n)
    a = np.where(kind == 1, dig(0.2), a)
    b = np.where(kind <= 1, dig(0.2), b)
    small = g.integers(-20, 21, n)
    b = np.where(kind == 2, -a + small, b)                           # long carries in a + b
    b = np.where(kind == 3, a + small, b)                            # and in a - b
    b = np.where(kind == 4, -(a << g.integers(1, 4, n)) + small, b)  # and in (a << k) + b
    b = np.where(kind == 5, r32() >> sh, b)
    q = r32() >> g.integers(0, 32, n)
    bb = r32() >> g.integers(0, 32, n)
    a, b = np.where(kind == 6, q * bb + g.integers(0, 16, n), a), np.where(kind == 6, bb, b)            # exact multiples and a little more
    a, b = np.where(kind == 7, -(q * bb) + small, a), np.where(kind == 7, bb * g.choice([-1, 1], n), b)
    b = np.where(kind == 8, g.integers(-17, 18, n), b)
    a = np.where(kind == 9, (1 << sh) + small, a)
    a, b = np.where(kind == 10, a >> sh, a), np.where(kind == 10, b >> g.integers(0, 32, n), b)
    # products whose low half has zeros in the middle
    odd = bb | 1
    inv = odd.copy()
    for _ in range(5):
        inv = inv * (2 - odd * inv)
    low = (g.integers(0, 16, n) | g.integers(0, 1 << 32, n) << 4 * g.integers(1, 9, n))
    a, b = np.where(kind == 11, inv * low, a), np.where(kind == 11, odd, b)
    return a & M32, b & M32


def mutate(g, a, b):
    n = len(a)
    k = g.integers(0, 6, n)
    na = np.where(k == 0, a ^ 1 << g.integers(0, 32, n), a)
    nb = np.where(k == 1, b ^ 1 << g.integers(0, 32, n), b)
    na = np.where(k == 2, a ^ g.integers(0, 16, n) << 4 * g.integers(0, 8, n), na)
    nb = np.where(k == 3, b ^ g.integers(0, 16, n) << 4 * g.integers(0, 8, n), nb)
    na, nb = np.where(k == 4, a + g.integers(-3, 4, n), na), np.where(k == 4, b ^ g.integers(0, 16, n) << 4 * g.integers(0, 8, n), nb)
    na, nb = np.where(k == 5, a ^ g.integers(0, 256, n) << 4 * g.integers(0, 7, n), na), np.where(k == 5, b ^ g.integers(0, 256, n) << 4 * g.integers(0, 7, n), nb)
    return na & M32, nb & M32


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("circuit")
    ap.add_argument("emb")
    ap.add_argument("out")
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--rounds", type=int, default=20)
    ap.add_argument("--size", type=int, default=4096)
    ap.add_argument("--known", default=None, help="coverage of earlier runs: only units that are still closed there are looked for")
    a = ap.parse_args()
    circuit = Circuit(os.path.join(a.circuit, "circuit.npz"))
    cols = np.array(columns(os.path.join(a.circuit, "COLUMNS.tsv")), dtype=np.int32)
    z = np.load(a.emb)
    lookup = {int(i): r for i, r in zip(z["ids"], z["rows"])}
    # ---- the starting points: one per instruction and place in its record
    starts = []
    for op in OPS:
        for signs in ((3, 5), (0xFFFFFF00, 0x81)) if op in DIV else ((3, 5),):
            code = [R.enc_b(op, 5, 6, 40) if op in R.B_OPS.values() else R.enc_r(op, 7, 5, 6)]
            regs = [0] * 32
            regs[5], regs[6] = (signs[0], 1) if op in DIV and signs[0] == 3 else signs
            if op in DIV:
                regs[5], regs[6] = (0xFFFFFFFF, 1) if op in ("divu", "remu") else (0x80000000, 1)      # all eight digits
            cpu = R.Cpu({100: code[0]}, np.zeros(R.RAM_WORDS), np.zeros(R.DROM_WORDS), regs, R.ROM_BASE + 400)
            toks = [R.T("GO")] + cpu.record()
            rom = np.zeros(R.ROM_WORDS, dtype=np.int64)
            rom[100] = R.rom_word(code[0], R.ROM_BASE + 400)
            m = Exact(circuit)
            m.reset()
            m.run(np.stack([lookup[248059]]))
            m.set_states(R.initial_states(regs, np.zeros(R.RAM_WORDS), rom, np.zeros(R.DROM_WORDS), 100))
            buf = np.zeros((len(toks), H, 2), dtype=np.int32)
            m.lib.ex_dump(C.c_void_p(m.M), buf.ctypes.data_as(C.c_void_p), 4)
            m.run(np.stack([lookup[R.TOK0 + t] for t in toks[:-1]]))
            for i, t in enumerate(toks[:-1]):
                fam, pay = R.split(t)
                k = {"QS": pay, "QD": (pay >> 4) + 1}.get(fam, 0 if fam == "GO" else 8)
                starts.append((op, k if op in DIV else None, fam, buf[i].copy()))
            if op in DIV:
                break
    print(len(starts), "starting points", flush=True)
    best = np.full((NL, NU), -np.inf)
    arg = np.zeros((NL, NU, 3), dtype=np.int64)        # starting point, a, b
    live = circuit.unit & (np.arange(NL)[:, None] >= 4)
    if a.known:
        live &= np.load(a.known)["n_open"] == 0
    t0, total, nbad = time.time(), 0, 0

    def task(job):
        si, seed, mode = job
        op, k, fam, x0 = starts[si]
        g = np.random.default_rng(seed)
        if mode == 0:
            x, y = randoms(g, op, a.size)
        else:                                          # around the best candidates of units that are still closed
            u = np.argwhere(live & (best <= 0) & np.isfinite(best) & (arg[:, :, 0] == si))
            if len(u) == 0:
                x, y = randoms(g, op, a.size)
            else:
                u = u[g.integers(0, len(u), a.size)]
                x, y = mutate(g, arg[u[:, 0], u[:, 1], 1], arg[u[:, 0], u[:, 1], 2])
                again = g.random(a.size) < 0.4
                x2, y2 = mutate(g, x, y)
                x, y = np.where(again, x2, x), np.where(again, y2, y)
        q = quotient_so_far(op, x, y, k) if k is not None else np.zeros(len(x), dtype=np.int64)
        b = np.concatenate([bits32(x), bits32(y), bits32(q)], 1)
        m = Exact(circuit)
        lb, lw, bad = np.full((NL, NU), -np.inf), np.zeros((NL, NU), dtype=np.int64), np.zeros(len(x), dtype=np.int32)
        nb = m.lib.ex_probe(C.c_void_p(m.M), x0.ctypes.data_as(C.c_void_p), 4, len(x), len(cols), _ptr(cols, C.c_int32), _ptr(b, C.c_uint8),
                            _ptr(lb, C.c_double), _ptr(lw, C.c_int64), C.c_int64(0), _ptr(bad, C.c_int32))
        return si, x, y, lb, lw, nb, bad

    def save():
        res = {}
        for L, u in np.argwhere(live & (best > 0)):
            si, x, y = arg[L, u]
            res[f"{L}.{u}"] = [starts[si][0], int(x), int(y), starts[si][1]]
        json.dump(res, open(a.out, "w"))
        np.savez_compressed(a.out.replace(".json", ".npz"), best=best, arg=arg, live=live)

    seed = 0
    for rnd in range(a.rounds):
        jobs = []
        for si in range(len(starts)):
            seed += 1
            jobs.append((si, seed, int(rnd >= 1 and rnd % 4 != 0)))
        with ThreadPoolExecutor(a.jobs) as ex:
            for si, x, y, lb, lw, nb, bad in ex.map(task, jobs):
                total += len(x)
                if nb:
                    nbad += nb
                    i = int(np.nonzero(bad)[0][0])
                    if nbad == nb:
                        print("a candidate left the range:", starts[si][:3], hex(int(x[i])), hex(int(y[i])), "code", int(bad[i]), flush=True)
                up = lb > best
                best[up] = lb[up]
                arg[up, 0], arg[up, 1], arg[up, 2] = si, x[lw[up]], y[lw[up]]
        print(f"round {rnd}: {total} candidates, {time.time() - t0:.0f} s, opened {int((live & (best > 0)).sum())} of {int(live.sum())} units looked for, "
              f"by layer {[int((live & (best > 0))[L].sum()) for L in range(4, NL)]}, out of range {nbad}", flush=True)
        if rnd % 10 == 9 or rnd == a.rounds - 1:
            save()


if __name__ == "__main__":
    main()
