"""Shared pieces of the rule tests: bit patterns, the exact row checker, the record of results."""
import ctypes as C
import hashlib
import json
import os
import platform
import subprocess
from concurrent.futures import ThreadPoolExecutor

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np  # noqa: E402
import torch  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
P2 = 2.0**-37                                            # a residual value x stands as x * 2^-37 behind the norm


def build():
    src, lib = os.path.join(HERE, "rowcheck.c"), os.path.join(HERE, "librowcheck.so")
    if not os.path.exists(lib) or os.path.getmtime(lib) < os.path.getmtime(src):
        subprocess.run(["gcc", "-O3", "-march=native", "-std=gnu11", "-shared", "-fPIC", "-o", lib, src, "-lm"], check=True)
    return C.CDLL(lib)


LIB = build()


class Result(C.Structure):
    _fields_ = [(k, C.c_int64) for k in ("rows", "exact", "inexact", "zero", "bad_exact", "bad_bound", "tiny", "first_bad")] + \
        [("worst", C.c_double), ("max_nz", C.c_int64)]


def ptr(a):
    return a.ctypes.data_as(C.c_void_p)


def bits(t):
    """bfloat16 tensor -> uint16 array"""
    return t.detach().to("cpu").contiguous().view(torch.int16).numpy().view(np.uint16)


def tensor(b, dev):
    """uint16 patterns -> bfloat16 tensor"""
    return torch.from_numpy(np.ascontiguousarray(b).view(np.int16).copy()).view(torch.bfloat16).to(dev)


def value(b):
    """uint16 patterns -> exact values as float64"""
    return (np.asarray(b, dtype=np.uint16).astype(np.uint32) << 16).view(np.float32).astype(np.float64)


def bf(v):
    """numbers that are bfloat16 numbers -> their patterns"""
    f = np.asarray(v, dtype=np.float32)
    u = np.atleast_1d(f).view(np.uint32)
    if (np.asarray(f, dtype=np.float64) != np.asarray(v, dtype=np.float64)).any() or (u & 0xFFFF).any():
        raise ValueError("not a bfloat16 number")
    return (u >> 16).astype(np.uint16).reshape(np.shape(v))


def round_f32(x):
    """the reference rounding of float32 numbers to bfloat16, with integers only"""
    u = np.ascontiguousarray(np.asarray(x, dtype=np.float32)).view(np.uint32)
    out = np.zeros(u.shape, dtype=np.uint16)
    LIB.round_f32(C.c_int64(u.size), ptr(u), ptr(out))
    return out


def norm0(b):
    """-0 and 0 are the same number"""
    return np.where((b & 0x7FFF) == 0, 0, b).astype(np.uint16)


POOL = ThreadPoolExecutor(max(1, min(16, (os.cpu_count() or 2))))


def check_rows(W, x, out, want_rows=False):
    """W: R x C patterns, x: C, out: R.  Returns the merged result (and the code of every row)."""
    W, x, out = np.ascontiguousarray(W), np.ascontiguousarray(x), np.ascontiguousarray(out)
    R, c = W.shape
    why = np.zeros(R, dtype=np.uint8)
    n = POOL._max_workers
    cut = [R * i // n for i in range(n + 1)]

    def job(i):
        r = Result()
        r.first_bad = -1
        a, b = cut[i], cut[i + 1]
        if b > a:
            LIB.check_rows(C.c_int64(b - a), C.c_int64(c), ptr(W[a:b]), ptr(x), ptr(out[a:b]), C.byref(r), ptr(why[a:b]))
            if r.first_bad >= 0:
                r.first_bad += a
        return r
    rs = list(POOL.map(job, range(n)))
    m = {k: sum(getattr(r, k) for r in rs) for k in ("rows", "exact", "inexact", "zero", "bad_exact", "bad_bound", "tiny")}
    m["first_bad"] = min([r.first_bad for r in rs if r.first_bad >= 0], default=-1)
    m["worst"], m["max_nz"] = max(r.worst for r in rs), max(r.max_nz for r in rs)
    return (m, why) if want_rows else m


def check_conv(W, X, out):
    W, X, out = np.ascontiguousarray(W), np.ascontiguousarray(X), np.ascontiguousarray(out)
    r = Result()
    r.first_bad = -1
    LIB.check_conv(C.c_int64(len(W)), ptr(W), ptr(X), ptr(out), C.byref(r), None)
    return {k: getattr(r, k) for k in ("rows", "exact", "inexact", "zero", "bad_exact", "bad_bound", "first_bad", "worst", "max_nz")}


class Record:
    """One line per test: rule, what was tested, cases, failures, how much of the allowed error was used."""

    def __init__(self, path, info):
        self.path, self.rows, self.info = path, [], info

    def add(self, rule, what, cases, failures, used=None, note=""):
        self.rows.append({"rule": rule, "test": what, "cases": int(cases), "failures": int(failures), "largest_share_of_allowed_error": used, "note": note})
        print(f"{rule:12s} {what:70s} cases {int(cases):12d}  failures {int(failures):8d}" + (f"  used {used:.3g}" if used is not None else "") +
              (f"  {note}" if note else ""), flush=True)
        json.dump({"machine": self.info, "tests": self.rows}, open(self.path, "w"), indent=1)


def machine(dev):
    b = torch.backends
    try:
        cpu = [x.split(":")[1].strip() for x in open("/proc/cpuinfo") if x.startswith("model name")][:1]
        flags = " ".join(sorted({f for x in open("/proc/cpuinfo") if x.startswith(("flags", "Features")) for f in x.split(":")[1].split()
                                 if f in ("avx2", "avx512f", "avx512_bf16", "avx512_vnni", "amx_bf16", "amx_tile", "bf16", "i8mm", "sve", "sve2", "asimd", "svebf16")}))
    except OSError:
        cpu, flags = [], ""
    if not cpu:
        r = subprocess.run("lscpu | grep -E 'Vendor ID|Model name|BIOS Model name'", shell=True, capture_output=True, text=True).stdout
        cpu = [" / ".join(x.split(":")[1].strip() for x in r.strip().split("\n") if ":" in x)]
    import transformers
    d = {"device": dev, "cpu": cpu[0] if cpu else "", "cpu_flags": flags, "arch": platform.machine(), "torch": torch.__version__, "transformers": transformers.__version__,
         "cpu_capability": b.cpu.get_cpu_capability(), "threads": torch.get_num_threads(), "onednn": bool(b.mkldnn.is_available() and torch._C._get_mkldnn_enabled())}
    if dev == "cuda":
        d.update(gpu=torch.cuda.get_device_name(0), cuda=torch.version.cuda, cudnn=b.cudnn.version(),
                 driver=os.popen("nvidia-smi --query-gpu=driver_version --format=csv,noheader").read().strip(),
                 allow_bf16_reduced_precision_reduction=b.cuda.matmul.allow_bf16_reduced_precision_reduction)
    try:
        import fla
        import triton
        d["fla"], d["triton"] = fla.__version__, triton.__version__
    except Exception:
        d["fla"] = None
    d["programs_sha256"] = {n: hashlib.sha256(open(os.path.join(HERE, n), "rb").read()).hexdigest() for n in ("rules.py", "common.py", "rowcheck.c")}
    return d
