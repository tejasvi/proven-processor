"""words_to_lean.py FILE.elf SOURCE.s OUT.lean   writes the program as Lean data: the words of the ELF file, each beside its line of the source"""
import re, struct, sys
b = open(sys.argv[1], "rb").read()
off, = struct.unpack_from("<I", b, 0x1C); size, n = struct.unpack_from("<HH", b, 0x2A); entry, = struct.unpack_from("<I", b, 0x18)
code = None
for i in range(n):
    t, o, v, _, f, m, fl, _ = struct.unpack_from("<8I", b, off + i * size)
    if t == 1: assert code is None and v == 0x40000 and f == m; code = b[o:o + f]
assert entry == 0x40000
words = struct.unpack("<%dI" % (len(code) // 4), code)
lines, heads = [], {}
for l in open(sys.argv[2]):
    l = l.rstrip()
    m = re.match(r"^(\w+:)?\s+(.*)$", l)
    if l.startswith("#"): heads.setdefault(len(lines), []).append(l[1:].strip())
    elif m and m[2]:
        text, _, com = m[2].partition("#")
        lines.append(((m[1] or ""), re.sub(r"\s+", " ", text).strip(), com.strip()))
assert len(lines) == len(words), (len(lines), len(words))
out = ["""/-
Adder.Program: a program for the chat.  It adds.  The text of a tool call names an expression, and the user reads its value, or "error" if it is no plain sum.
The expression is what stands behind the second '>' up to the next '<'.  A plain sum: numbers of decimal digits with plus signs between them; blanks and line ends may stand around a number.
Each word stands beside its text in the usual assembler notation.  Registers: t0, t1, t2 are x5, x6, x7; a0 to a5 are x10 to x15; a7 is x17; t3, t4 are x28, x29.
-/
import Step32

namespace Adder

/-- the program, %d words; its first word stands at address 0x40000 -/
def program : List Step32.Word := [""" % len(words)]
for i, (w, (lab, text, com)) in enumerate(zip(words, lines)):
    if i:
        for h in heads.get(i, []): out.append("  -- " + h)
    out.append(("  0x%08x%s -- %3d  %-7s%-20s%s" % (w, "]" if i + 1 == len(words) else ",", i, lab, text, "  # " + com if com else "")).rstrip())
out += ["", "end Adder", ""]
open(sys.argv[3], "w").write("\n".join(out))
print(len(words), "words")
