#!/usr/bin/env python3
"""compare_word.py ROMW AUTHOR_DIR OUT.json PROCESSES [PIECES]

The host's stored word: the author's function rom_word (original file chipformer/rv/ref.py) against the Lean definition RomWord.romWord (compiled program ROMW), for
  all      every one of the 2^32 instruction words, each at one of the 65,536 addresses of the code memory (scattered);
  branch   all 4,096 branch offsets at all 65,536 addresses;
  jump     all 1,048,576 jump offsets at 256 addresses each (all 65,536 addresses occur);
  auipc    all 1,048,576 upper constants at the 64 pages of the code memory.
Counts the words on which the two differ by (part, opcode, funct3), with one example each: word, address, author's word, Lean's word.
PIECES limits the number of pieces of the first part (a short try).
"""
import json
import multiprocessing as mp
import subprocess
import sys
import threading
import time
from array import array

romw, author, out, procs = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
pieces = int(sys.argv[5]) if len(sys.argv) > 5 else 1 << 14
sys.path.insert(0, author)
from chipformer.rv import ref  # noqa: E402

N = 1 << 18


def lean(d):
    p = subprocess.Popen([romw], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    t = threading.Thread(target=lambda: (p.stdin.write(d.tobytes()), p.stdin.close()))
    t.start()
    r = array("I")
    r.frombytes(p.stdout.read())
    t.join()
    assert p.wait() == 0 and 2 * len(r) == len(d)
    return r


def branch(j):
    i = j >> 16
    im, f3 = i << 1, (0, 1, 4, 5, 6, 7)[i % 6]
    return ((im >> 12 & 1) << 31 | (im >> 5 & 63) << 25 | (i * 7 & 31) << 20 | (i * 11 & 31) << 15 | f3 << 12 | (im >> 1 & 15) << 8 | (im >> 11 & 1) << 7 | 0x63,
            0x40000 + 4 * (j & 0xFFFF))


def jump(j):
    im, k = (j & 0xFFFFF) << 1, j >> 20
    return ((im >> 20 & 1) << 31 | (im >> 1 & 1023) << 21 | (im >> 11 & 1) << 20 | (im >> 12 & 255) << 12 | (j * 13 & 31) << 7 | 0x6F,
            0x40000 + 4 * ((k ^ (j & 255)) << 8 | k))


def auipc(j):
    return (j & 0xFFFFF) << 12 | (j * 13 & 31) << 7 | 0x17, 0x40000 + 4096 * (j >> 20) + 4 * (j * 31 & 1023)


def every(j):
    return j, 0x40000 + 4 * (j * 2654435761 >> 13 & 0xFFFF)


KIND = {"branch": branch, "jump": jump, "auipc": auipc, "all": every}


def piece(job):
    kind, k = job
    g, f = KIND[kind], ref.rom_word
    d, a = array("I"), array("I")
    for j in range(k * N, (k + 1) * N):
        w, pc = g(j)
        d.append(w)
        d.append(pc)
        a.append(f(w, pc))
    b = lean(d)
    r = {}
    if a != b:
        for i in range(N):
            if a[i] != b[i]:
                x = d[2 * i]
                e = r.setdefault(f"{x & 127:#04x} funct3={x >> 12 & 7}", [0, hex(x), hex(d[2 * i + 1]), hex(a[i]), hex(b[i])])
                e[0] += 1
    return kind, N, r


if __name__ == "__main__":
    t0 = time.time()
    jobs = [("branch", k) for k in range(1 << 10)] + [("jump", k) for k in range(1 << 10)] + [("auipc", k) for k in range(1 << 8)] + [("all", k) for k in range(pieces)]
    if pieces < 1 << 14:
        jobs = [j for j in jobs if j[0] == "all" or j[1] % 64 == 0]
    r = {}
    with mp.Pool(procs) as pool:
        for i, (kind, n, d) in enumerate(pool.imap_unordered(piece, jobs, chunksize=1)):
            e = r.setdefault(kind, {"words": 0, "differ": {}})
            e["words"] += n
            for k, v in d.items():
                q = e["differ"].setdefault(k, [0] + v[1:])
                q[0] += v[0]
            if i % 512 == 0:
                print(i, len(jobs), round(time.time() - t0), flush=True)
    r["seconds"] = round(time.time() - t0)
    json.dump(r, open(out, "w"), indent=1)
    print(json.dumps(r, indent=1))
