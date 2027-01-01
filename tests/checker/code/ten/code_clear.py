"""The 21 'empty' columns that the embedding fills (the token's own code): what the first feed-forward part writes into them.
Each must have the two units  -max(128 x, 0) / 128  and  +max(-128 x, 0) / 128 of its own value x: together they add -x, whatever x is.
usage: python3 -I code_clear.py FILE_DIR"""
import struct, sys
from fractions import Fraction
num = lambda p: Fraction(struct.unpack("<f", struct.pack("<I", int(p) << 16))[0])


def form(row):
    c, o = Fraction(0), {}
    for e in row.split():
        j, p = map(int, e.split(":"))
        j -= 2560
        if j < 62:
            c += num(p) * 8                                # 2^40 / 2^37
        else:
            o[j] = num(p) / 2 ** 37
    return c, o


rows = [l.rstrip("\n").split("\t") for l in open(f"{sys.argv[1]}/file_0.txt")]
ok = 0
for s in range(194, 215):
    us = [r for r in rows if int(r[1].split(":")[0]) - 2560 == s]
    got = sorted((num(r[1].split(":")[1]) * form(r[2])[0], form(r[2])[1] == {}, form(r[3])[0], tuple(form(r[3])[1].items())) for r in us)
    ok += got == [(Fraction(-1, 128), True, 0, ((s, 128),)), (Fraction(1, 128), True, 0, ((s, -128),))]
print("columns that the first feed-forward part sets back to 0 for every value (adds -max(x,0) + max(-x,0) = -x):", ok, "of 21")
