#!/usr/bin/env python3
"""check_run.py RUN_DIR PROGRAMS.jsonl REALRUN_DIR   the tokens that the published model wrote for the hash program: are they those of the emulator, and are the last eight numbers the digest?
Reads the numbers of the text with the same rule as `numbers` in Sha/Numbers.lean."""
import json
import os
import sys

import numpy as np

sys.path.insert(0, sys.argv[3])
import rvhost as R
from run_common import CLOSE, expected_ids

run = sys.argv[1]


def name(t):
    """family name and payload of a token number"""
    i = t - R.TOK0
    for n in R.BASE:
        if R.BASE[n] <= i < R.BASE[n] + R.SIZE[n]:
            return n, i - R.BASE[n]
    return None, i


def numbers(ids):
    out, p = [], []
    sx = lambda v, b: (v - (1 << b) if v >> b - 1 else v) & 0xFFFFFFFF
    for t in ids:
        n, k = name(int(t))
        if n == "V":
            p.append(k)
            continue
        if n == "F0":
            out.append(sx(k, 15))
        elif n == "F1":
            out.append(sx(p[0] + (k << 15), 30))
        elif n == "F2":
            out.append(p[0] + (p[1] << 15) + (k << 30))
        p = []
    return out


for x in open(sys.argv[2]):
    p = json.loads(x)
    if not os.path.exists(os.path.join(run, p["name"] + ".npz")):
        continue
    z = np.load(os.path.join(run, p["name"] + ".npz"))
    ids, win = z["ids"], z["win"] if "win" in z else np.zeros(0)
    n0 = len(p.get("prefix", [CLOSE]))
    want, _ = expected_ids(p, None, 10**6)
    same = len(want) == len(ids) and all(int(a) == int(b) for a, b in zip(want, ids))
    nums = numbers(ids[n0:])
    dig = "".join("%08x" % v for v in nums[-8:])
    best = f"; every next token has the greatest score of the whole vocabulary: {bool((win[:-1][n0:] == ids[1:][n0:]).all())}" if len(win) else ""
    print(f"{p['name']}: {len(ids) - n0 - 1} tokens behind the start token, equal to the emulator: {same}; {len(nums)} numbers, the last eight {dig}, equal to hashlib: {dig == p['sha256']}{best}")
