"""ival b / 2^133 against the definition of the 16-bit format (the upper half of an IEEE single), for every finite pattern."""
import struct, sys
from fractions import Fraction
bad = 0; n = 0; odd = []
for line in open(sys.argv[1]):
    b, v = map(int, line.split())
    e = b >> 7 & 255
    if e == 255:
        odd.append(b); continue
    x = Fraction(struct.unpack("<f", struct.pack("<I", b << 16))[0])
    n += 1
    bad += x != Fraction(v, 2 ** 133)
print("finite patterns", n, "different", bad, "patterns of infinity / not a number (not compared)", len(odd))
