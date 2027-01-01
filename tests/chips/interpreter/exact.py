"""Python side of the exact interpreter: loads the sparse circuit, sets the states, runs token rows.

    c = Circuit("data/circuit.npz")
    m = Exact(c); m.reset(states); res = m.run(rows)      # rows: n x 3968 bfloat16 patterns (embedding rows of the tokens)

res is n x 11 x 1408: the machine columns of the residual stream after each layer, as bfloat16 patterns.
"""
import ctypes as C
import os
import subprocess

import numpy as np

from stfile import bf16_parts, bf16_value

NL, H, OFF, NK, NV, HD, NU, NCH = 11, 3968, 2560, 16, 32, 128, 9216, 8192
KINDS = ["qkv", "z", "a", "b", "out", "gate", "up", "down"]
SUMS = ["projection q/k/v", "convolution", "output gate z", "decay / write gate", "out_proj", "gate_proj", "up_proj", "down_proj"]
ERRORS = ["none", "constant columns", "norm range", "sum not exact", "not a bfloat16 number", "silu range", "sigmoid range", "decay range",
          "key not one-hot", "query not one- or two-hot", "write not exact", "read range", "residual sum", "row too long", "rounding depends on the order", "rounding errors do not cancel"]


def build(folder=None):
    d = folder or os.path.dirname(os.path.abspath(__file__))
    src, lib = os.path.join(d, "exact.c"), os.path.join(d, "libexact.so")
    if not os.path.exists(lib) or os.path.getmtime(lib) < os.path.getmtime(src):
        subprocess.run(["gcc", "-O3", "-march=native", "-std=gnu11", "-Wall", "-shared", "-fPIC", "-o", lib + ".tmp", src], check=True)
        os.replace(lib + ".tmp", lib)
    return lib


class Stats(C.Structure):
    _fields_ = [("n_open", C.c_int64 * NU * NL), ("n_write", C.c_int64 * NV * NL), ("n_read", C.c_int64 * NV * NL),
                ("n_empty", C.c_int64 * NV * NL), ("n_half", C.c_int64 * NV * NL), ("n_clear", C.c_int64 * NV * NL),
                ("n_col", C.c_int64 * HD * NV * NL), ("n_q", C.c_int64 * HD * NK * NL), ("n_k", C.c_int64 * HD * NK * NL),
                ("n_wide", C.c_int64 * 8 * NL), ("n_twohot", C.c_int64 * NL), ("n_rounded", C.c_int64 * NU * NL), ("n_bent", C.c_int64 * H * NL), ("min_open", C.c_double), ("max_closed", C.c_double),
                ("max_abs", C.c_int64 * 8 * NL), ("max_square", C.c_double), ("max_data", C.c_double)]


def _ptr(a, t):
    return a.ctypes.data_as(C.POINTER(t))


class Circuit:
    """The sparse circuit as arrays for the C side; the fixed numbers (norms, A_log, head norm) are checked here."""

    def __init__(self, path):
        z = np.load(path)
        self.lib = C.CDLL(build())
        self.lib.ex_new.restype = C.c_void_p
        self.lib.ex_clone.restype = C.c_void_p
        self.lib.ex_stats.restype = C.POINTER(Stats)
        self.lib.ex_stats_size.restype = C.c_int64
        assert self.lib.ex_stats_size() == C.sizeof(Stats)
        self.mats, self.rest = [], []
        self.vh_live = np.stack([z[f"L{L}.vh_live"] for L in range(NL)])
        self.unit = np.stack([z[f"L{L}.unit"] for L in range(NL)])
        self.norm = z["norm"]
        self.csr = {}
        for L in range(NL):
            if (z[f"L{L}.innorm"] & 0x7FFF).any() or (z[f"L{L}.postnorm"] & 0x7FFF).any():
                raise ValueError("a norm weight of the machine's layers is not 0")
            if (z[f"L{L}.alog"] & 0x7FFF).any() or (z[f"L{L}.hnorm"] != 0x3F80).any():
                raise ValueError("A_log is not 0 or the head norm is not 1")
            row = []
            for k in KINDS:
                p, c, v = z[f"L{L}.{k}.ptr"].astype(np.int64), z[f"L{L}.{k}.col"].astype(np.int32), z[f"L{L}.{k}.val"]
                m, e = bf16_parts(v)
                row.append((p, c, m, e))
                self.csr[L, k] = (p, c, v)
            self.mats.append(row)
            cm, ce = bf16_parts(z[f"L{L}.conv"].reshape(-1))
            dm, de = bf16_parts(z[f"L{L}.dt"])
            self.rest.append((cm, ce, dm, de, self.vh_live[L].astype(np.uint8), self.unit[L].astype(np.uint8)))
        self._no_overflow(z)
        self.proto = self.lib.ex_new()
        self.attach(self.proto)

    @staticmethod
    def _no_overflow(z):
        """Within the checked range of the norm (constant columns 8, squares of all others together below 2^56 before the norm) no linear map
        of any layer can reach 2^127 in any order of adding: no infinity, so no undefined product with a closed gate."""
        bound = np.full(H, 2.0**-9)
        bound[OFF:OFF + 62] = 8.0
        for L in range(NL):
            for k in ("qkv", "z", "a", "b", "gate", "up"):
                p, c = z[f"L{L}.{k}.ptr"], z[f"L{L}.{k}.col"]
                w = np.abs(bf16_value(z[f"L{L}.{k}.val"])) * bound[c]
                if len(c) and np.bincount(np.repeat(np.arange(len(p) - 1), np.diff(p)), weights=w).max() >= 2.0**127:
                    raise ValueError(f"layer {L}, {k}: a row could overflow")

    def attach(self, M):
        for L in range(NL):
            for i, (p, c, m, e) in enumerate(self.mats[L]):
                if self.lib.ex_matrix(C.c_void_p(M), L, i, _ptr(p, C.c_int64), _ptr(c, C.c_int32), _ptr(m, C.c_int32), _ptr(e, C.c_int32),
                                      len(p) - 1):
                    raise ValueError("a row is too long")
            cm, ce, dm, de, vh, un = self.rest[L]
            self.lib.ex_rest(C.c_void_p(M), L, _ptr(cm, C.c_int32), _ptr(ce, C.c_int32), _ptr(dm, C.c_int32), _ptr(de, C.c_int32),
                             _ptr(vh, C.c_uint8), _ptr(un, C.c_uint8))


class ExactError(ArithmeticError):
    pass


class Exact:
    def __init__(self, circuit):
        self.c, self.lib = circuit, circuit.lib
        self.M = self.lib.ex_clone(C.c_void_p(circuit.proto))
        self.lib.ex_n_low.restype = C.c_int64

    def __del__(self):
        try:
            self.lib.ex_free(C.c_void_p(self.M))
        except Exception:
            pass

    def low(self, mode):
        """what becomes of results smaller than 2^-126: 0 stop, 1 rounded as the standard asks, 2 zero, 3 and 4 the number +-2^-126 (see exact.c)"""
        self.lib.ex_low(C.c_void_p(self.M), mode)

    def n_low(self):
        """how many results were below the range so far, and the columns of the residual stream where they arrived"""
        cols = np.zeros(H, dtype=np.uint8)
        n = self.lib.ex_n_low(C.c_void_p(self.M), _ptr(cols, C.c_uint8))
        return int(n), np.nonzero(cols)[0].tolist()

    def reset(self):
        self.lib.ex_reset(C.c_void_p(self.M))

    def set_states(self, states):
        """states: {layer: array 32 x 128 x 128}, the recurrent states written by the host: integers, or float64 numbers of at most 24 bits."""
        for L in range(NL):
            v = states.get(L)
            if v is not None and np.asarray(v).dtype.kind == "f":
                f, e = np.frexp(v)
                m = f * 2.0**24
                if (m != np.rint(m)).any():
                    raise ValueError("a state number has more than 24 bits")
                m, e = np.ascontiguousarray(m, dtype=np.int32), np.ascontiguousarray(e - 24, dtype=np.int32)
                self.lib.ex_state_me(C.c_void_p(self.M), L, _ptr(m, C.c_int32), _ptr(e, C.c_int32))
                continue
            v = np.zeros((NV, HD, HD), dtype=np.int32) if v is None else np.ascontiguousarray(v, dtype=np.int32)
            self.lib.ex_state(C.c_void_p(self.M), L, _ptr(v, C.c_int32))

    def get_state(self, L):
        m, e = np.zeros((NV, HD, HD), dtype=np.int32), np.zeros((NV, HD, HD), dtype=np.int32)
        self.lib.ex_get_state(C.c_void_p(self.M), L, _ptr(m, C.c_int32), _ptr(e, C.c_int32))
        return m, e

    def run(self, rows, strict=True):
        rows = np.ascontiguousarray(rows, dtype=np.uint16)
        n = len(rows)
        m, e = bf16_parts(rows)
        m, e = np.ascontiguousarray(m), np.ascontiguousarray(e)
        out = np.zeros((n, NL, H - OFF), dtype=np.uint16)
        done = self.lib.ex_run(C.c_void_p(self.M), n, _ptr(m, C.c_int32), _ptr(e, C.c_int32), _ptr(out, C.c_uint16))
        if done < n:
            err = (C.c_int * 5)()
            v = C.c_double()
            self.lib.ex_error(C.c_void_p(self.M), err, C.byref(v))
            msg = (f"{ERRORS[err[0]]}: layer {err[1]}, {SUMS[err[2]] if 0 <= err[2] < 8 else err[2]}, index {err[3]}, position {err[4]}, "
                   f"value {v.value!r}")
            if strict:
                raise ExactError(msg)
            self.error = msg
            return out[:done]
        return out

    def stats(self):
        return self.lib.ex_stats(C.c_void_p(self.M)).contents
