"""What each instruction must do, as formulas over literals, written from the RISC-V manual (RV32I, M, Zba), and the tokens in which
the machine has to report it. Nothing here comes from the circuit."""

U = {n: i for i, n in enumerate(
    "ILLEGAL LUI AUIPC MISA ADDI SLTI SLTIU XORI ORI ANDI SLLI SRLI SRAI ADD SUB SLL SLT SLTU XOR SRL SRA OR AND LB LH LW LBU LHU SB SH "
    "SW BEQ BNE BLT BGE BLTU BGEU JAL JALR ECALL EBREAK FENCE MUL MULH MULHSU MULHU DIV DIVU REM REMU SH1ADD SH2ADD SH3ADD".split())}
IMM = "ADDI SLTI SLTIU XORI ORI ANDI SLLI SRLI SRAI".split()
REG = "ADD SUB SLL SLT SLTU XOR SRL SRA OR AND".split()
LOADS, STORES = "LB LH LW LBU LHU".split(), "SB SH SW".split()
BRANCH = "BEQ BNE BLT BGE BLTU BGEU".split()
ZBA = {"SH1ADD": 1, "SH2ADD": 2, "SH3ADD": 3}
MULDIV = "MUL MULH MULHSU MULHU DIV DIVU REM REMU".split()
CAUSE = dict(illegal=0, ebreak=1, misaligned_load=2, misaligned_store=3, load_range=4, store_range=5, bad_jump=6, ecall=7)


def shift(g, a, sh, kind):
    """a << sh, a >> sh, or the arithmetic shift right, by the 5 bits sh (a chain of five multiplexers)."""
    x = list(a)
    fill = a[31] if kind == "A" else 0
    for k in range(5):
        n = 1 << k
        y = ([0] * n + x[:32 - n]) if kind == "L" else x[n:] + [fill] * n
        x = g.mux(sh[k], y, x)
    return x


def alu(g, op, a, b):
    base = op[:-1] if op.endswith("I") and op != "SLTI" else op
    base = {"SLTI": "SLT", "SLTIU": "SLTU"}.get(op, base)
    neg = lambda x: [y ^ 1 for y in x]
    if base == "ADD":
        return g.add(a, b)[0]
    if base == "SUB":
        return g.add(a, neg(b), 1)[0]
    if base in ("SLL", "SRL", "SRA"):
        return shift(g, a, b[:5], {"SLL": "L", "SRL": "R", "SRA": "A"}[base])
    if base == "SLTU":
        return [g.ult(a, b)] + [0] * 31
    if base == "SLT":
        return [g.ult(a[:31] + [a[31] ^ 1], b[:31] + [b[31] ^ 1])] + [0] * 31
    if base == "XOR":
        return [g.xor(x, y) for x, y in zip(a, b)]
    if base == "OR":
        return [g.or_(x, y) for x, y in zip(a, b)]
    if base == "AND":
        return [g.and_(x, y) for x, y in zip(a, b)]
    if op in ZBA:
        k = ZBA[op]
        return g.add([0] * k + a[:32 - k], b)[0]
    raise KeyError(op)


def taken(g, op, a, b):
    eq = g.equal(a, b)
    lt = g.ult(a[:31] + [a[31] ^ 1], b[:31] + [b[31] ^ 1])
    ltu = g.ult(a, b)
    return {"BEQ": eq, "BNE": eq ^ 1, "BLT": lt, "BGE": lt ^ 1, "BLTU": ltu, "BGEU": ltu ^ 1}[op]


class Record:
    """For every position j of the record: a list of (condition, family, payload literals); the conditions exclude each other. Where
    none holds, the record has no further token (or the instruction is not in the scenario)."""

    def __init__(self):
        self.at = {}

    def put(self, j, cond, fam, pay=()):
        if cond != 0:
            self.at.setdefault(j, []).append((cond, fam, list(pay)))


def value_record(g, r, cond, rdnz, v, first=0):
    """The record of an instruction that writes v: as few 15-bit pieces as its sign-extended size needs; NT when rd = x0."""
    s15 = g.or_(g.all_(v[14:32]), g.all_([x ^ 1 for x in v[14:32]]))
    s30 = g.or_(g.all_(v[29:32]), g.all_([x ^ 1 for x in v[29:32]]))
    w = g.and_(cond, rdnz)
    r.put(first, g.and_(w, s15), "F0", v[0:15])
    r.put(first, g.and_(w, s15 ^ 1), "V", v[0:15])
    r.put(first + 1, g.all_([w, s15 ^ 1, s30]), "F1", v[15:30])
    r.put(first + 1, g.all_([w, s15 ^ 1, s30 ^ 1]), "V", v[15:30])
    r.put(first + 2, g.all_([w, s15 ^ 1, s30 ^ 1]), "F2", v[30:32])
    if first == 0:
        r.put(0, g.and_(cond, rdnz ^ 1), "NT")


def trap(g, r, cond, cause, pc):
    r.put(0, cond, "FLT", g.const(cause, 3))
    for k in range(8):
        r.put(1 + k, cond, "HEX", pc[4 * (7 - k):4 * (8 - k)])
    r.put(9, cond, "HALT")


def record(g, op, f, s):
    """The record of instruction `op` with fields f (rd, imm, ... as the instruction word has them) in the state s: a = x[rs1],
    b = x[rs2], pc (32 literals), and the memory word at each address (functions word(kind) for ram, rodata, text)."""
    r = Record()
    a, b, pc = s["a"], s["b"], s["pc"]
    if op == "ILLEGAL":
        trap(g, r, 1, CAUSE["illegal"], pc)
    elif op == "EBREAK":
        trap(g, r, 1, CAUSE["ebreak"], pc)
    elif op == "FENCE":
        r.put(0, 1, "NT")
    elif op == "LUI":
        value_record(g, r, 1, f["rdnz"], [0] * 12 + f["imm20"])
    elif op == "AUIPC":
        value_record(g, r, 1, f["rdnz"], g.add(pc, [0] * 12 + f["imm20"])[0])
    elif op in IMM:
        value_record(g, r, 1, f["rdnz"], alu(g, op, a, f["imm"]))
    elif op in REG or op in ZBA:
        value_record(g, r, 1, f["rdnz"], alu(g, op, a, b))
    elif op in LOADS:
        ea = g.add(a, f["imm"])[0]
        s["ea"] = ea
        size = {"LB": 0, "LBU": 0, "LH": 1, "LHU": 1, "LW": 2}[op]
        mis = g.any_(ea[:size])
        ram = g.all_([x ^ 1 for x in ea[15:]])                                   # below 0x8000
        ro = g.and_(g.all_([x ^ 1 for x in ea[18:]]), ea[17])                    # 0x20000 .. 0x3FFFF
        tx = g.all_([x ^ 1 for x in ea[16:]] + [ea[15]] + [x ^ 1 for x in ea[11:15]])  # 0x8000 .. 0x87FF
        w = g.mux(ram, s["ram"], g.mux(ro, s["rodata"], s["text"]))
        w = g.mux(ea[1], w[16:] + [0] * 16, w)
        w = g.mux(ea[0], w[8:] + [0] * 8, w)
        v = {"LW": w, "LHU": w[:16] + [0] * 16, "LBU": w[:8] + [0] * 24, "LH": w[:16] + [w[15]] * 16, "LB": w[:8] + [w[7]] * 24}[op]
        ok = g.any_([ram, ro, tx])
        trap(g, r, mis, CAUSE["misaligned_load"], pc)
        trap(g, r, g.and_(mis ^ 1, ok ^ 1), CAUSE["load_range"], pc)
        value_record(g, r, g.and_(mis ^ 1, ok), f["rdnz"], v)
    elif op in STORES:
        ea = g.add(a, f["imm"])[0]
        s["ea"] = ea
        size = {"SB": 0, "SH": 1, "SW": 2}[op]
        mis = g.any_(ea[:size])
        ram = g.all_([x ^ 1 for x in ea[15:]])
        trap(g, r, mis, CAUSE["misaligned_store"], pc)
        trap(g, r, g.and_(mis ^ 1, ram ^ 1), CAUSE["store_range"], pc)
        ok = g.and_(mis ^ 1, ram)
        if op == "SW":
            r.put(0, g.and_(ok, ea[6] ^ 1), "ST0")
            r.put(0, g.and_(ok, ea[6]), "ST1")
        else:
            old, n = s["ram"], 8 if op == "SB" else 16
            m = []
            for i in range(32):
                here = 1  # bit i lies in the bytes that are written
                if op == "SB":
                    here = g.all_([ea[k] if i >> (3 + k) & 1 else ea[k] ^ 1 for k in (0, 1)])
                else:
                    here = ea[1] if i >> 4 & 1 else ea[1] ^ 1
                m.append(g.ite(here, b[i % n], old[i]))
            r.put(0, ok, "V", m[0:15])
            r.put(1, ok, "V", m[15:30])
            r.put(2, ok, "V", m[30:32])
            r.put(3, g.and_(ok, ea[6] ^ 1), "SS0")
            r.put(3, g.and_(ok, ea[6]), "SS1")
            s["merged"] = m
    elif op in BRANCH or op in ("JAL", "JALR"):
        if op == "JALR":
            t = g.add(a, f["imm"])[0]
            t, go = [0] + t[1:], 1
        else:
            t, go = g.add(pc, f["imm"])[0], 1 if op == "JAL" else taken(g, op, a, b)
        good = g.all_([t[0] ^ 1, t[1] ^ 1, t[18]] + [x ^ 1 for x in t[19:]])     # a word of the code memory
        trap(g, r, g.and_(go, good ^ 1), CAUSE["bad_jump"], pc)
        r.put(0, g.and_(go, good), "J", t[2:18])
        r.put(0, go ^ 1, "NT")
    elif op == "ECALL":
        one = lambda n: g.all_([a[i] if n >> i & 1 else a[i] ^ 1 for i in range(32)])
        r.put(0, one(1), "BYTE", b[:9])
        r.put(0, one(93), "HALT")
        trap(g, r, g.and_(one(1) ^ 1, one(93) ^ 1), CAUSE["ecall"], pc)
    else:
        raise KeyError(op)
    return r


def rom_fields(g, op, w, pc):
    """The instruction's fields as formulas, and the 25 field bits that the program memory's word must hold for them (rd slot 5,
    rs1 slot 5, rs2 slot 5, spare 10). w = the fields of the instruction word: rd, rs1, rs2 (5 literals each), imm12, imm20, immb
    (13), immj (21)."""
    f = {}
    zero = [0] * 5
    pcw = pc[2:18]
    if op in IMM or op in LOADS or op == "JALR":
        i = w["imm12"]
        if op in ("SLLI", "SRLI", "SRAI"):
            i = i[:5] + [0] * 7
        f["imm"] = i + [i[11]] * 20
        slots = (w["rd"], w["rs1"], i[:5], i[5:12] + [0] * 3)
    elif op in STORES:
        i = w["imm12"]
        f["imm"] = i + [i[11]] * 20
        slots = (w["rs2"], w["rs1"], i[:5], i[5:12] + [0] * 3)
    elif op in BRANCH:
        i = [0] + w["immb"]
        f["imm"] = i + [i[12]] * 19
        t = g.add(pc, f["imm"])[0]
        bad = g.all_([t[0] ^ 1, t[1] ^ 1, t[18]] + [x ^ 1 for x in t[19:]]) ^ 1
        slots = (i[2:7], w["rs1"], w["rs2"], i[7:13] + [bad] + [0] * 3)
    elif op == "JAL":
        i = [0] + w["immj"]
        f["imm"] = i + [i[20]] * 11
        t = g.add(pc, f["imm"])[0]
        bad = g.all_([t[0] ^ 1, t[1] ^ 1, t[18]] + [x ^ 1 for x in t[19:]]) ^ 1
        k = t[2:18]
        slots = (w["rd"], k[:5], k[5:10], k[10:16] + [bad] + [0] * 3)
    elif op == "LUI":
        f["imm20"] = w["imm20"]
        slots = (w["rd"], w["imm20"][:5], w["imm20"][5:10], w["imm20"][10:20])
    elif op == "AUIPC":
        f["imm20"] = w["imm20"]
        t = g.add(pc, [0] * 12 + w["imm20"])[0][12:]
        slots = (w["rd"], t[:5], t[5:10], t[10:20])
    elif op == "ECALL":
        slots = (zero, g.const(17, 5), g.const(10, 5), [0] * 10)
    elif op in ("ILLEGAL", "EBREAK", "FENCE"):
        slots = (zero, zero, zero, [0] * 10)
    else:
        slots = (w["rd"], w["rs1"], w["rs2"], [0] * 10)
    f["rdnz"] = g.any_(w["rd"])
    f["slots"] = slots
    del pcw
    return f
