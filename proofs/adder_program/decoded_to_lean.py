"""decoded_to_lean.py Program.lean Decoded.lean   the decoded instruction of every word of the program, as Lean definitions w0, w1, ..."""
import re, sys
words = [int(x, 16) for x in re.findall(r"^  (0x[0-9a-f]{8})[,\]]", open(sys.argv[1]).read(), re.M)]
text = re.findall(r"^  0x[0-9a-f]{8}[,\]] --\s+\d+  (.*)$", open(sys.argv[1]).read(), re.M)
assert len(words) == len(text) == 107
def dec(w):
    o, rd, f3, r1, r2, f7 = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25
    if o == 0x37: return ".lui %d 0x%x" % (rd, w >> 12)
    if o == 0x13 and f3 in (0, 7): return ".opImm .%s %d %d 0x%x" % ({0: "add", 7: "and"}[f3], rd, r1, w >> 20)
    if o == 0x13 and f3 == 5 and f7 == 0: return ".shiftImm .srl %d %d %d" % (rd, r1, r2)
    if o == 0x33: return ".op .%s %d %d %d" % ({(0, 0): "add", (1, 5): "divu", (1, 7): "remu"}[f7, f3], rd, r1, r2)
    if o == 0x03 and f3 == 2: return ".load .word false %d %d 0x%x" % (rd, r1, w >> 20)
    if o == 0x23 and f3 == 2: return ".store .word %d %d 0x%x" % (r1, r2, f7 << 5 | rd)
    if o == 0x63: return ".branch .%s %d %d 0x%x" % ({0: "eq", 1: "ne", 6: "ltu"}[f3], r1, r2, (w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1)
    if o == 0x6F: return ".jal %d 0x%x" % (rd, (w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1)
    if w == 0x73: return ".ecall"
    raise SystemExit("word %x" % w)
out = ["""/-
Adder.Decoded: the decoded instructions of the program, one name for each word.  (Written by a script from the words.  That they are the decoded words of `Adder.Program` is checked by the kernel wherever a path uses them.)
-/
import Adder.Path

namespace Adder

open Step32 (Inst)
"""]
for i, w in enumerate(words): out.append("abbrev w%d : Inst := %s" % (i, dec(w)))
out += ["", "end Adder", ""]
open(sys.argv[2], "w").write("\n".join(out))
