"""The host's part: the public function ref.rom_word, which turns an instruction word into the machine's 4-byte word, against my own
decoder (isa.h, written from the manual), for every 32-bit word.

usage: decoder.py GENERATOR_DIR LIB.so OUT.json PROCESSES [LOG2_WORDS]

1. all 2^32 words, each at one of the 65,536 program counters (scattered);
2. all branch offsets x all program counters; all 2^20 jump offsets x 256 program counters and every distinct target sum;
   all 2^20 upper immediates x all 64 values of the program counter's upper part.
"""
import ctypes
import json
import multiprocessing as mp
import sys
import time

import numpy as np

gen, lib, out, procs = sys.argv[1:5]
LOG2 = int(sys.argv[5]) if len(sys.argv) > 5 else 32
sys.path.insert(0, gen)
from chipformer.rv import ref  # noqa: E402

L = ctypes.CDLL(lib)
P = ctypes.POINTER(ctypes.c_uint32)


def mine(w, pc):
    r = np.empty(len(w), np.uint32)
    L.predecode_many(w.ctypes.data_as(P), pc.ctypes.data_as(P), r.ctypes.data_as(P), ctypes.c_long(len(w)))
    return r


def ops(w):
    r = np.empty(len(w), np.uint32)
    L.op_many(w.ctypes.data_as(P), r.ctypes.data_as(P), ctypes.c_long(len(w)))
    return r


def compare(w, pc):
    """{(opcode, funct3, what mine says): [count, first example]} of the words on which the two differ."""
    f = ref.rom_word
    theirs = np.fromiter((f(a, b) for a, b in zip(w.tolist(), pc.tolist())), np.uint32, len(w))
    m = mine(w, pc)
    bad = np.flatnonzero(theirs != m)
    d = {}
    if len(bad):
        o = ops(w[bad])
        for i, k in zip(bad.tolist(), o.tolist()):
            x = int(w[i])
            key = f"{x & 127:#04x} f3={x >> 12 & 7} mine={'illegal' if k == 0 else k}"
            e = d.setdefault(key, [0, hex(x), hex(int(pc[i])), hex(int(theirs[i])), hex(int(m[i]))])
            e[0] += 1
    return d


def part1(k):
    n = 1 << 18
    w = np.arange(k * n, (k + 1) * n, dtype=np.uint64)
    if LOG2 < 32:
        w = (w * 0x9E3779B1) & 0xFFFFFFFF
    pc = 0x40000 + 4 * ((w * 2654435761 >> 13) & 0xFFFF)
    return n, compare(w.astype(np.uint32), pc.astype(np.uint32))


def branch(i):
    """offset number i (12 bits) at all program counters"""
    pc = (0x40000 + 4 * np.arange(65536, dtype=np.uint32)).astype(np.uint32)
    im = i << 1
    f3 = (0, 1, 4, 5, 6, 7)[i % 6]
    w = (im >> 12 & 1) << 31 | (im >> 5 & 63) << 25 | (i * 7 & 31) << 20 | (i * 11 & 31) << 15 | f3 << 12 | (im >> 1 & 15) << 8 | (im >> 11 & 1) << 7 | 0x63
    return 65536, compare(np.full(65536, w, np.uint32), pc)


def jal(i):
    """all program counters of the residue class i mod 256 of the word index, 4096 offsets each: every offset meets 256 counters"""
    n = 1 << 18
    k = np.arange(i * n, (i + 1) * n, dtype=np.uint64)
    im = (k & 0xFFFFF) << 1
    pc = 0x40000 + 4 * ((k >> 20) * 257 % 65536)
    w = (im >> 20 & 1) << 31 | (im >> 1 & 1023) << 21 | (im >> 11 & 1) << 20 | (im >> 12 & 255) << 12 | (k * 13 & 31) << 7 | 0x6F
    return n, compare(w.astype(np.uint32), pc.astype(np.uint32))


def auipc(i):
    n = 1 << 18
    k = np.arange(i * n, (i + 1) * n, dtype=np.uint64)
    pc = 0x40000 + 4 * ((k >> 20) * 1024 + (k * 37 & 1023))
    w = (k & 0xFFFFF) << 12 | (k * 13 & 31) << 7 | 0x17
    return n, compare(w.astype(np.uint32), pc.astype(np.uint32))


if __name__ == "__main__":
    t0 = time.time()
    res = {}
    with mp.Pool(int(procs)) as pool:
        for nm, f, count in (("all words", part1, 1 << (LOG2 - 18)), ("branch offsets x program counters", branch, 4096),
                             ("jump offsets x 256 program counters", jal, 1 << 10), ("upper immediates x program counter's upper part", auipc, 1 << 8)):
            total, d = 0, {}
            for i, (n, x) in enumerate(pool.imap_unordered(f, range(count), chunksize=4)):
                total += n
                for k, e in x.items():
                    if k in d:
                        d[k][0] += e[0]
                    else:
                        d[k] = e
                if i % 1024 == 1023:
                    print(nm, i + 1, "of", count, f"{time.time() - t0:.0f} s", len(d), flush=True)
            res[nm] = dict(words=total, differing=d)
            print(nm, total, "words; words that differ:", json.dumps(d, indent=1), flush=True)
    json.dump(res, open(out, "w"), indent=1)
