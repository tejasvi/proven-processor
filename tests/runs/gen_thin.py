"""One short program that touches most parts: arithmetic, memory at every width, a loop, a call, multiplication, division, output, halt."""
import json
import sys

import rvhost as R

I, S, B, Rr = R.enc_i, R.enc_s, R.enc_b, R.enc_r
code = R.li(5, 0x12345678) + R.li(6, -77) + [
    Rr("add", 7, 5, 6), Rr("sub", 8, 5, 6), Rr("xor", 9, 5, 6), Rr("sll", 10, 5, 6), Rr("sra", 11, 6, 5), Rr("slt", 12, 6, 5), Rr("sltu", 13, 6, 5),
    I("addi", 14, 0, 0x140), S("sw", 5, 14, 0), S("sb", 6, 14, 5), S("sh", 5, 14, 10), I("lw", 15, 14, 0), I("lb", 16, 14, 5), I("lhu", 18, 14, 10),
    I("addi", 20, 0, 3), I("addi", 21, 21, 5), I("addi", 20, 20, -1), B("bne", 20, 0, -8),
    R.enc_j(1, 12), R.ECALL, I("addi", 0, 0, 0),
    Rr("mul", 22, 5, 6), Rr("mulhsu", 23, 6, 5), Rr("div", 24, 5, 6), Rr("rem", 25, 5, 6), Rr("divu", 26, 6, 0), Rr("sh2add", 27, 5, 6),
    I("addi", 10, 0, 65), I("addi", 17, 0, 1), R.ECALL, I("addi", 17, 0, 93), R.ECALL]
json.dump({"name": "thin", "pc": R.ROM_BASE + 40, "regs": [0] * 32, "max_tokens": 200, "rom": {"10": code}, "ram": {"80": [1, 2, 3, 4]}},
          open(sys.argv[1], "w"))
