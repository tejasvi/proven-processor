"""Small programs for run_exact: one instruction in a given or a random state."""
import random

import spec as SP

M32 = 0xFFFFFFFF


def enc(op, rd, rs1, rs2, imm):
    """The instruction word, from the manual's formats."""
    r = lambda f7, f3, o=0x33: f7 << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | rd << 7 | o
    i = lambda f3, o: (imm & 4095) << 20 | rs1 << 15 | f3 << 12 | rd << 7 | o
    if op in ("LUI", "AUIPC"):
        return (imm & 0xFFFFF) << 12 | rd << 7 | (0x37 if op == "LUI" else 0x17)
    if op in ("SLLI", "SRLI", "SRAI"):
        return (32 if op == "SRAI" else 0) << 25 | (imm & 31) << 20 | rs1 << 15 | (1 if op == "SLLI" else 5) << 12 | rd << 7 | 0x13
    t = dict(ADDI=0, SLTI=2, SLTIU=3, XORI=4, ORI=6, ANDI=7)
    if op in t:
        return i(t[op], 0x13)
    t = dict(ADD=(0, 0), SUB=(32, 0), SLL=(0, 1), SLT=(0, 2), SLTU=(0, 3), XOR=(0, 4), SRL=(0, 5), SRA=(32, 5), OR=(0, 6), AND=(0, 7), MUL=(1, 0),
             MULH=(1, 1), MULHSU=(1, 2), MULHU=(1, 3), DIV=(1, 4), DIVU=(1, 5), REM=(1, 6), REMU=(1, 7), SH1ADD=(16, 2), SH2ADD=(16, 4), SH3ADD=(16, 6))
    if op in t:
        return r(*t[op])
    t = dict(LB=0, LH=1, LW=2, LBU=4, LHU=5)
    if op in t:
        return i(t[op], 3)
    if op == "JALR":
        return i(0, 0x67)
    t = dict(SB=0, SH=1, SW=2)
    if op in t:
        return (imm >> 5 & 127) << 25 | rs2 << 20 | rs1 << 15 | t[op] << 12 | (imm & 31) << 7 | 0x23
    t = dict(BEQ=0, BNE=1, BLT=4, BGE=5, BLTU=6, BGEU=7)
    if op in t:
        return (imm >> 12 & 1) << 31 | (imm >> 5 & 63) << 25 | rs2 << 20 | rs1 << 15 | t[op] << 12 | (imm >> 1 & 15) << 8 | (imm >> 11 & 1) << 7 | 0x63
    if op == "JAL":
        return (imm >> 20 & 1) << 31 | (imm >> 1 & 1023) << 21 | (imm >> 11 & 1) << 20 | (imm >> 12 & 255) << 12 | rd << 7 | 0x6F
    return {"ECALL": 0x73, "EBREAK": 0x100073, "FENCE": 0x0FF0000F, "ILLEGAL": 0}[op]


def program(op, v, at_max):
    """A program file for run_exact from the example's integers (hex strings)."""
    x = lambda k: int(v.get(k, "0x0"), 16)
    f = {k: x(k) for k in ("rd", "rs1", "rs2", "imm12", "imm20", "immb", "immj", "w", "A", "B", "C", "ram", "ro", "text")}
    imm = f["imm20"] if op in ("LUI", "AUIPC") else f["immb"] << 1 if op in SP.BRANCH else f["immj"] << 1 if op == "JAL" else f["imm12"]
    regs = {}
    slots = {"rd": f["rd"], "rs1": f["rs1"], "rs2": f["rs2"]}
    if op == "ECALL":
        slots = {"rs1": 17, "rs2": 10}
    for k, val in (("rs2" if op in SP.STORES else "rd", "C"), ("rs1", "A"), ("rs2", "B")):
        if k in slots and slots[k] and not (op in SP.STORES and k == "rs2" and val == "B"):
            regs.setdefault(slots[k], f[val])
    if op in SP.IMM + SP.LOADS + ["JALR"]:
        regs.pop(slots["rs2"], None) if slots["rs2"] not in (slots["rd"], slots["rs1"]) else None
        r2 = (imm & 31)
        if r2 and r2 not in regs:
            regs[r2] = f["B"]
    if op in SP.STORES and (imm & 31) and (imm & 31) not in regs:
        regs[imm & 31] = f["B"]
    n = 63 if at_max else 0
    if f["w"] < n:
        return None
    lines = [f"pc {0x40000 + 4 * f['w']:x}", f"n {n}", "records 1", f"code {0x40000 + 4 * f['w']:x} {enc(op, f['rd'], f['rs1'], f['rs2'], imm):x}"]
    lines += [f"reg {k:x} {val:x}" for k, val in regs.items()]
    s = imm & 0xFFF
    ea = (regs.get(slots.get("rs1"), 0) + (s - 4096 if s >> 11 else s)) & M32
    if "address" in v:  # the words that the memory heads deliver at this address, for any instruction
        e = x("address")
        lines += [f"ram {e & 0x7FFC:x} {f['ram']:x}", f"rodata {0x20000 + (e & 0x1FFFC):x} {f['ro']:x}"]
        if 0x8010 <= e & 0xFFFF < 0x8510:
            lines.append(f"text {e & 0xFFFC:x} {f['text']:x}")
    elif op in SP.LOADS + SP.STORES:
        if ea < 0x8000:
            lines.append(f"ram {ea & ~3:x} {f['ram']:x}")
        elif 0x20000 <= ea < 0x40000:
            lines.append(f"rodata {ea & ~3:x} {f['ro']:x}")
        elif 0x8010 <= ea < 0x8510:
            lines.append(f"text {ea & ~3:x} {f['text']:x}")
    return "\n".join(lines) + "\n"


def random_state(op, rnd=random):
    sp = lambda: rnd.choice([0, 1, M32, 1 << 31, (1 << 31) - 1, 1 << rnd.randrange(32), rnd.getrandbits(32), rnd.getrandbits(32) >> rnd.randrange(32),
                             (1 << rnd.randrange(32)) - 1, rnd.randrange(0x8800), 0x20000 + rnd.randrange(0x20000), 0x40000 + rnd.randrange(0x40000)])
    rd, r1, r2 = rnd.sample(range(1, 32), 3)
    v = dict(rd=rd if rnd.random() < .9 else 0, rs1=r1, rs2=r2, imm12=rnd.choice([0, 2047, 2048, 4095, rnd.randrange(4096), rnd.randrange(64)]),
             imm20=rnd.getrandbits(20), immb=rnd.choice([32, 0x7FE, 0x800, rnd.randrange(4096) & ~1]), immj=rnd.choice([rnd.getrandbits(17) & ~1, rnd.getrandbits(20)]),
             w=rnd.randrange(3000, 60000), A=sp(), B=sp(), C=sp(), ram=rnd.getrandbits(32), ro=rnd.getrandbits(32), text=rnd.getrandbits(32))
    return {k: hex(x) for k, x in v.items()}
