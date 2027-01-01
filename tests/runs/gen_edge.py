"""Programs that run past the last word of the 256 KB code memory (byte address 0x7FFFC), without any jump."""
import json
import sys

import rvhost as R

I = R.enc_i
LAST = R.ROM_WORDS - 1
START = {"0": [I("addi", 6, 6, 7), I("addi", 7, 6, 100), R.EBREAK]}      # what stands in the first words: x6 += 7, x7 = x6 + 100, stop
regs = [0] * 32
P = []


def prog(name, first, words, extra=None, regs_=None, max_tokens=120):
    rom = dict(START)
    rom[str(first)] = words
    rom.update(extra or {})
    P.append({"name": name, "pc": R.ROM_BASE + 4 * first, "regs": regs_ or regs, "max_tokens": max_tokens, "rom": rom})


prog("end_8_additions", LAST - 7, [I("addi", 5, 5, 1)] * 8)
prog("end_refresh_on_the_edge", LAST - 62, [I("addi", 5, 5, 1)] * 63)                 # the counter's refresh falls on the first word past the end
prog("end_branch_not_taken", LAST - 2, [I("addi", 5, 0, 1), I("addi", 8, 0, 2), R.enc_b("beq", 5, 8, -8)])
prog("end_store_then_wrap", LAST - 1, [I("addi", 5, 0, 77), R.enc_s("sw", 5, 0, 0x120)], {"0": [I("lw", 6, 0, 0x120), R.EBREAK]})
prog("end_link", LAST - 1, [I("addi", 5, 0, 1), R.enc_j(1, -400)], {str(LAST - 100): [I("addi", 6, 1, 0), I("jalr", 0, 1, 0)]})
prog("end_taken_branch", LAST - 1, [I("addi", 5, 0, 1), R.enc_b("bne", 5, 0, -400)], {str(LAST - 100): [I("addi", 6, 0, 3), R.EBREAK]})
with open(sys.argv[1], "w") as f:
    for p in P:
        f.write(json.dumps(p) + "\n")
