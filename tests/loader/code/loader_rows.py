"""The states that a loader must write, as proofs/src/Chip/Written.lean says them: a second writing in Python.

bit_row, reg_row, table_rows, ram_idx   the Lean definitions bitRow, regRow, tableRow, ramIdx
written                                 the structure Written, field by field, for any states
load_states                             the states loadS (loader_lean.py compares them with the values that Lean itself computes)

State array: [layer 0..10][value head 0..31][row 0..127][column 0..127]; the Lean index (l, j, x) is layer (l - 1) / 2, value head 2 j + x.
"""
import json

import numpy as np

A = 16777216.0
# the columns of a register row belong to these bits (regCols): bits 0..14 have three sources, 15..29 two, 30 and 31 one; bits 2..19 also the link
SRC = [(3 if i < 15 else 2 if i < 30 else 1) + (2 <= i < 20) for i in range(32)]
BIT_OF = [i for i in range(32) for _ in range(SRC[i])]
FIRST = [BIT_OF.index(i) + 2 for i in range(32)]


def bit_row(n, a):
    """a row with its constants and the n lowest bits of a (a: array of numbers; one row each)"""
    a = np.atleast_1d(np.asarray(a, dtype=np.uint64))
    r = np.zeros((len(a), 128))
    r[:, :2] = A
    for i in range(n):
        r[:, 2 + i] = 128.0 * ((a >> np.uint64(i)) & np.uint64(1))
    return r


def reg_row(w):
    r = np.zeros(128)
    r[:2] = A
    for i in range(32):
        r[FIRST[i]] = 128.0 * (int(w) >> i & 1)
    return r


def table_rows(words, base):
    """128 rows of a read-only table from word `base` on"""
    r = np.zeros((128, 128))
    r[:, :2] = A
    for c in range(64):
        half, k, b = c // 32, c % 32 // 4, c % 4
        rows = np.arange(half * 64, half * 64 + 64)
        r[rows, 2 + c] = (words[base + 16 * (rows % 64) + 8 * half + k] >> (8 * b)) & 255
    return r


def ram_idx(h, r):
    """words of key head h (0..31) in row r: value head 0 and 1"""
    return 4096 * (h // 16) + 32 * r + h % 16


def two_words(text):
    """twoWords: two words of the text buffer as one number of 64 bits"""
    t = np.asarray(text, dtype=np.uint64)
    return t[::2] | t[1::2] << np.uint64(32)


def written(S, rom, drom, text, reg, ram, anchor, n):
    """`Written` for the states S: {field: [rows that the field asks for, rows of S that are not so]}"""
    at = lambda l, j, x=0: S[(l - 1) // 2, 2 * j + x]
    res = {}

    def put(field, ok):
        a = res.setdefault(field, [0, 0])
        ok = np.atleast_1d(ok)
        a[0] += ok.size
        a[1] += int((~ok).sum())

    empty = lambda t: ~t.any(-1)
    same = lambda t, u: (t == u).all(-1)
    word_rows = lambda t, k, w: empty(t) & (w == 0) | same(t, bit_row(k, w))
    flag = lambda t: empty(t) | same(t, bit_row(1, 0)) | same(t, bit_row(1, 1))
    counter = lambda k: 128.0 * 0.5**k * (np.arange(128) == 2)
    con = A * (np.arange(128) < 2)
    rows = np.arange(128)
    put("run", flag(at(1, 4)[:1]))
    put("arm", flag(at(1, 5)[:1]))
    put("cap", empty(at(3, 0)[:1]) | any(same(at(3, 0)[0], counter(k)) for k in range(81)))
    for j in range(8):
        for x in range(2):
            t = at(11, j, x)
            put("dig", (t[:, :2] == A).all(1) & ((t[:, 2:6] == 0) | (t[:, 2:6] == 128)).all(1) & empty(t[:, 6:]))
    two = two_words(text)
    for x in range(2):
        put("text", word_rows(at(19, 0, x)[1:81], 64, two[2 * rows[1:81] + x]))
    put("text0", not (np.any(text[:4]) or np.any(text[324:])))
    put("pc", same(at(1, 0)[:1], bit_row(16, anchor)))
    put("cnt0", same(at(1, 1)[:1], counter(n)))
    put("cnt1", same(at(1, 1)[1:2], con))
    for h in range(32):
        for x in range(2):
            put("rom", same(at(5, h, x) if h < 16 else at(7, h - 16, x), table_rows(rom, 2048 * h + 1024 * x)))
    for p in range(3):
        put("reg", np.array([same(at(9, p)[r], reg_row(reg[r])) for r in range(1, 32)]))
    for h in range(4):
        for x in range(2):
            put("quo", same(at(9, 3 + h, x)[:1], con))
    for h in range(16):
        for x in range(2):
            put("drom", same(at(17, h, x), table_rows(drom, 2048 * h + 1024 * x)))
            put("ram1", word_rows(at(13, h, x), 32, ram[ram_idx(h, rows) + 16 * x]))
            put("ram2", word_rows(at(15, h, x), 32, ram[ram_idx(16 + h, rows) + 16 * x]))
            if 3 <= h < 7:
                put("others", empty(at(9, h, x)[1:]))
    for j in (0, 4, 5):
        put("others", empty(at(1, j)[1:]))
    for j in range(3):
        put("others", empty(at(9, j)[[0, *range(32, 128)]]))
    for x in range(2):
        put("others", empty(at(19, 0, x)[[0, *range(81, 128)]]))
    return res


def token_bytes(path):
    """the first 16 bytes of every text token, from the tokenizer file (its alphabet writes each byte as one letter)"""
    t = json.load(open(path, encoding="utf-8"))
    keep = [b for b in range(256) if 33 <= b <= 126 or 161 <= b <= 172 or 174 <= b <= 255]
    letter = {chr(b): b for b in keep}
    letter.update({chr(256 + i): b for i, b in enumerate(b for b in range(256) if b not in set(keep))})
    return {i: bytes(letter[c] for c in s)[:16].ljust(16, b"\0") for s, i in t["model"]["vocab"].items()}


def load_states(rom, drom, text, reg, ram, anchor, n, digits=None):
    """loadS of Written.lean; rom, drom, text, ram: arrays of 32-bit words. digits: the digit file [table 0..7][128] (loadS has 0).
    loadS has the constants in all rows 1..127 of the counter of instructions, here as in the host's states they stand in row 1 only: Written does not ask for the others"""
    S = np.zeros((11, 32, 128, 128))
    at = lambda l, j, x: S[(l - 1) // 2, 2 * j + x]
    at(1, 0, 0)[0] = bit_row(16, anchor)[0]
    at(1, 1, 0)[0, 2] = 128.0 * 0.5**n
    at(1, 1, 0)[1, :2] = A
    for j in range(16):
        for x in range(2):
            at(5, j, x)[:] = table_rows(rom, 2048 * j + 1024 * x)
            at(7, j, x)[:] = table_rows(rom, 2048 * (16 + j) + 1024 * x)
            at(17, j, x)[:] = table_rows(drom, 2048 * j + 1024 * x)
            rows = np.arange(128)
            at(13, j, x)[:] = bit_row(32, ram[ram_idx(j, rows) + 16 * x])
            at(15, j, x)[:] = bit_row(32, ram[ram_idx(16 + j, rows) + 16 * x])
    for j in range(3):
        for r in range(1, 32):
            at(9, j, 0)[r] = reg_row(reg[r])
    for j in range(3, 7):
        for x in range(2):
            at(9, j, x)[0, :2] = A
    for j in range(8):
        for x in range(2):
            at(11, j, x)[:] = bit_row(4, digits[2 * (j % 4) + x] if digits is not None else np.zeros(128, int))
    for x in range(2):
        for r in range(1, 81):
            w = int(text[2 * (2 * r + x)]) | int(text[2 * (2 * r + x) + 1]) << 32
            at(19, 0, x)[r] = bit_row(64, w)[0]
    return S
