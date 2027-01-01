// RV32I + M + Zba, written from the ISA manual, and the token records in which the machine reports each instruction.
#pragma once
#include <cstdint>
#include <string>
#include <vector>
typedef uint32_t u32; typedef int32_t i32; typedef uint64_t u64; typedef int64_t i64;

enum Fam { V, F0, F1, F2, J, R, BYTE, FLT, HEX, QS, QD, BD, NT, ST0, ST1, SS0, SS1, HALT, GO, SC, QTEXT, OTHERTEXT };
static const char* FAMN[] = {"V", "F0", "F1", "F2", "J", "R", "BYTE", "FLT", "HEX", "QS", "QD", "BD", "NT", "ST0", "ST1", "SS0", "SS1", "HALT", "GO", "SC", "Q", "TEXT"};
struct Tok { int fam; int pay; bool operator==(const Tok& o) const { return fam == o.fam && pay == o.pay; } };
inline std::string show(Tok t) { return std::string(FAMN[t.fam]) + (t.fam < NT || t.fam >= QTEXT ? "(" + std::to_string(t.pay) + ")" : ""); }
inline bool is_final(int f) { return f == F0 || f == F1 || f == F2 || f == J || f == R || f == BYTE || f == NT || f == ST0 || f == ST1 || f == SS0 || f == SS1 || f == HALT; }

enum Op { ILLEGAL, LUI, AUIPC, MISA, ADDI, SLTI, SLTIU, XORI, ORI, ANDI, SLLI, SRLI, SRAI, ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND,
          LB, LH, LW, LBU, LHU, SB, SH, SW, BEQ, BNE, BLT, BGE, BLTU, BGEU, JAL, JALR, ECALL, EBREAK, FENCE,
          MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU, SH1ADD, SH2ADD, SH3ADD, NOPS };
static const char* OPN[] = {"ILLEGAL", "LUI", "AUIPC", "MISA", "ADDI", "SLTI", "SLTIU", "XORI", "ORI", "ANDI", "SLLI", "SRLI", "SRAI", "ADD", "SUB", "SLL", "SLT", "SLTU", "XOR", "SRL", "SRA", "OR", "AND",
          "LB", "LH", "LW", "LBU", "LHU", "SB", "SH", "SW", "BEQ", "BNE", "BLT", "BGE", "BLTU", "BGEU", "JAL", "JALR", "ECALL", "EBREAK", "FENCE",
          "MUL", "MULH", "MULHSU", "MULHU", "DIV", "DIVU", "REM", "REMU", "SH1ADD", "SH2ADD", "SH3ADD"};
struct Ins { int op; int rd, rs1, rs2; i32 imm; };
inline i32 sext(u32 v, int b) { return (i32)(v << (32 - b)) >> (32 - b); }

inline Ins decode(u32 w) {
  u32 opc = w & 127, rd = w >> 7 & 31, f3 = w >> 12 & 7, rs1 = w >> 15 & 31, rs2 = w >> 20 & 31, f7 = w >> 25;
  i32 iI = (i32)w >> 20, iS = sext((f7 << 5) | rd, 12), iU = (i32)(w & 0xFFFFF000u);
  i32 iB = sext((w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13);
  i32 iJ = sext((w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1, 21);
  Ins bad{ILLEGAL, 0, 0, 0, 0};
  switch (opc) {
    case 0x37: return {LUI, (int)rd, 0, 0, iU};
    case 0x17: return {AUIPC, (int)rd, 0, 0, iU};
    case 0x6F: return {JAL, (int)rd, 0, 0, iJ};
    case 0x67: return f3 == 0 ? Ins{JALR, (int)rd, (int)rs1, 0, iI} : bad;
    case 0x63: { static const int o[] = {BEQ, BNE, -1, -1, BLT, BGE, BLTU, BGEU}; return o[f3] < 0 ? bad : Ins{o[f3], 0, (int)rs1, (int)rs2, iB}; }
    case 0x03: { static const int o[] = {LB, LH, LW, -1, LBU, LHU, -1, -1}; return o[f3] < 0 ? bad : Ins{o[f3], (int)rd, (int)rs1, 0, iI}; }
    case 0x23: { static const int o[] = {SB, SH, SW}; return f3 > 2 ? bad : Ins{o[f3], 0, (int)rs1, (int)rs2, iS}; }
    case 0x13:
      if (f3 == 1) return f7 == 0 ? Ins{SLLI, (int)rd, (int)rs1, 0, (i32)rs2} : bad;
      if (f3 == 5) return f7 == 0 ? Ins{SRLI, (int)rd, (int)rs1, 0, (i32)rs2} : f7 == 32 ? Ins{SRAI, (int)rd, (int)rs1, 0, (i32)rs2} : bad;
      { static const int o[] = {ADDI, -1, SLTI, SLTIU, XORI, -1, ORI, ANDI}; return {o[f3], (int)rd, (int)rs1, 0, iI}; }
    case 0x33: {
      static const int o0[] = {ADD, SLL, SLT, SLTU, XOR, SRL, OR, AND}, o1[] = {MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU};
      int op = f7 == 0 ? o0[f3] : f7 == 1 ? o1[f3] : f7 == 32 && f3 == 0 ? SUB : f7 == 32 && f3 == 5 ? SRA : f7 == 16 && f3 == 2 ? SH1ADD : f7 == 16 && f3 == 4 ? SH2ADD : f7 == 16 && f3 == 6 ? SH3ADD : ILLEGAL;
      return op == ILLEGAL ? bad : Ins{op, (int)rd, (int)rs1, (int)rs2, 0};
    }
    case 0x0F: return {FENCE, 0, 0, 0, 0};
    case 0x73: if (w == 0x73) return {ECALL, 0, 17, 10, 0}; if (w == 0x100073) return {EBREAK, 0, 0, 0, 0}; return bad;  // counter registers: outside
  }
  return bad;
}

const u32 CODE = 0x40000, CODE_END = 0x80000, RODATA = 0x20000, RODATA_END = 0x40000, RAM_END = 0x8000, TEXT = 0x8000, TEXT_END = 0x8800;
inline bool in_code(u32 a) { return a % 4 == 0 && a >= CODE && a < CODE_END; }

// the 4-byte word that the host must put into the program memory for instruction word w at address pc (as the project documents it)
inline u32 pack(int op, u32 a, u32 b, u32 c, u32 s) { return (op | (s & 1) << 7) | (a << 3 | (s >> 1 & 7)) << 8 | (b << 3 | (s >> 4 & 7)) << 16 | (c << 3 | (s >> 7 & 7)) << 24; }
inline u32 predecode(u32 w, u32 pc) {
  Ins i = decode(w); u32 im = (u32)i.imm;
  switch (i.op) {
    case LUI: { u32 u = im >> 12; return pack(LUI, i.rd, u & 31, u >> 5 & 31, u >> 10); }
    case AUIPC: { u32 u = (pc + im) >> 12; return pack(AUIPC, i.rd, u & 31, u >> 5 & 31, u >> 10); }
    case ADDI: case SLTI: case SLTIU: case XORI: case ORI: case ANDI: case SLLI: case SRLI: case SRAI: case LB: case LH: case LW: case LBU: case LHU: case JALR:
      return pack(i.op, i.rd, i.rs1, im & 31, im >> 5 & 127);
    case SB: case SH: case SW: return pack(i.op, i.rs2, i.rs1, im & 31, im >> 5 & 127);
    case BEQ: case BNE: case BLT: case BGE: case BLTU: case BGEU: { u32 o = im >> 2 & 0x7FF; return pack(i.op, o & 31, i.rs1, i.rs2, o >> 5 | (u32)!in_code(pc + im) << 6); }
    case JAL: { u32 t = pc + im, k = (t - CODE) >> 2 & 0xFFFF; return pack(JAL, i.rd, k & 31, k >> 5 & 31, k >> 10 | (u32)!in_code(t) << 6); }
    case ECALL: return pack(ECALL, 0, 17, 10, 0);
    case EBREAK: case FENCE: case ILLEGAL: return pack(i.op, 0, 0, 0, 0);
    default: return pack(i.op, i.rd, i.rs1, i.rs2, 0);
  }
}

inline u32 alu(int op, u32 a, u32 b) {
  i32 sa = (i32)a, sb = (i32)b; int sh = b & 31;
  switch (op) {
    case ADD: case ADDI: return a + b;
    case SUB: return a - b;
    case SLL: case SLLI: return a << sh;
    case SRL: case SRLI: return a >> sh;
    case SRA: case SRAI: return (u32)(sa >> sh);
    case SLT: case SLTI: return sa < sb;
    case SLTU: case SLTIU: return a < b;
    case XOR: case XORI: return a ^ b;
    case OR: case ORI: return a | b;
    case AND: case ANDI: return a & b;
    case MUL: return a * b;
    case MULH: return (u32)((u64)((i64)sa * (i64)sb) >> 32);
    case MULHSU: return (u32)((u64)((i64)sa * (i64)(u64)b) >> 32);
    case MULHU: return (u32)((u64)a * (u64)b >> 32);
    case DIV: return b == 0 ? 0xFFFFFFFFu : (a == 0x80000000u && b == 0xFFFFFFFFu) ? a : (u32)(sa / sb);
    case DIVU: return b == 0 ? 0xFFFFFFFFu : a / b;
    case REM: return b == 0 ? a : (a == 0x80000000u && b == 0xFFFFFFFFu) ? 0 : (u32)(sa % sb);
    case REMU: return b == 0 ? a : a % b;
    case SH1ADD: return (a << 1) + b;
    case SH2ADD: return (a << 2) + b;
    case SH3ADD: return (a << 3) + b;
  }
  return 0;
}
inline bool branch(int op, u32 a, u32 b) {
  switch (op) { case BEQ: return a == b; case BNE: return a != b; case BLT: return (i32)a < (i32)b; case BGE: return (i32)a >= (i32)b; case BLTU: return a < b; default: return a >= b; }
}

struct Ref {  // the state of the program as the specification has it, and the record that must be printed for the next instruction
  u32 x[32] = {0}; std::vector<u32> ram, rodata, text, code;  // words; code holds instruction words
  u32 pc = CODE; int n = 0;                                    // n: instructions finished since the last jump or refresh
  bool halted = false; int fault = -1; int last_op = -1; bool left_code = false; u64 steps = 0;
  Ref() : ram(8192, 0), rodata(32768, 0), text(512, 0), code(65536, 0) {}
  static void value(std::vector<Tok>& t, u32 v) {
    i32 s = (i32)v;
    if (s >= -(1 << 14) && s < (1 << 14)) t.push_back({F0, (int)(v & 0x7FFF)});
    else if (s >= -(1 << 29) && s < (1 << 29)) { t.push_back({V, (int)(v & 0x7FFF)}); t.push_back({F1, (int)(v >> 15 & 0x7FFF)}); }
    else { t.push_back({V, (int)(v & 0x7FFF)}); t.push_back({V, (int)(v >> 15 & 0x7FFF)}); t.push_back({F2, (int)(v >> 30)}); }
  }
  std::vector<Tok> trap(int cause) {
    std::vector<Tok> t{{FLT, cause}};
    for (int i = 7; i >= 0; i--) t.push_back({HEX, (int)(pc >> 4 * i & 15)});
    t.push_back({HALT, 0}); halted = true; fault = cause; return t;
  }
  std::vector<Tok> record() {
    if (n == 63) { n = 0; last_op = -2; return {{R, (int)((pc - CODE) >> 2 & 0xFFFF)}}; }
    if (pc >= CODE_END || pc < CODE) { left_code = true; last_op = -3; return trap(6); }  // no code there: the machine must stop (its own cause: bad jump)
    Ins i = decode(code[(pc - CODE) >> 2 & 0xFFFF]);
    last_op = i.op; steps++;
    u32 a = x[i.rs1], b = x[i.rs2]; std::vector<Tok> t;
    auto wr = [&](u32 v) { if (i.rd) { x[i.rd] = v; value(t, v); } else t.push_back({NT, 0}); pc += 4; n++; };
    auto jump = [&](u32 to, bool link) { if (!in_code(to)) { t = trap(6); return; } if (link && i.rd) x[i.rd] = pc + 4; pc = to; n = 0; t.push_back({J, (int)((to - CODE) >> 2)}); };
    switch (i.op) {
      case ILLEGAL: return trap(0);
      case EBREAK: return trap(1);
      case LUI: wr((u32)i.imm); break;
      case AUIPC: wr(pc + (u32)i.imm); break;
      case JAL: jump(pc + (u32)i.imm, true); break;
      case JALR: jump((a + (u32)i.imm) & ~1u, true); break;
      case BEQ: case BNE: case BLT: case BGE: case BLTU: case BGEU:
        if (branch(i.op, a, b)) jump(pc + (u32)i.imm, false); else { t.push_back({NT, 0}); pc += 4; n++; }
        break;
      case LB: case LBU: case LH: case LHU: case LW: {
        u32 e = a + (u32)i.imm; int sz = i.op == LW ? 4 : (i.op == LH || i.op == LHU) ? 2 : 1;
        if (e % sz) return trap(2);
        u32 w;
        if (e < RAM_END) w = ram[e >> 2]; else if (e >= RODATA && e < RODATA_END) w = rodata[(e - RODATA) >> 2]; else if (e >= TEXT && e < TEXT_END) w = text[(e - TEXT) >> 2]; else return trap(4);
        w >>= 8 * (e & 3);
        wr(i.op == LB ? (u32)(i32)(int8_t)w : i.op == LBU ? (w & 255) : i.op == LH ? (u32)(i32)(int16_t)w : i.op == LHU ? (w & 65535) : w);
        break;
      }
      case SB: case SH: case SW: {
        u32 e = a + (u32)i.imm; int sz = i.op == SW ? 4 : i.op == SH ? 2 : 1;
        if (e % sz) return trap(3);
        if (e >= RAM_END) return trap(5);
        int hi = e >> 6 & 1; u32& m = ram[e >> 2];
        if (i.op == SW) { m = b; t.push_back({hi ? ST1 : ST0, 0}); }
        else {
          int s = 8 * (e & 3); u32 k = (i.op == SB ? 255u : 65535u) << s; m = (m & ~k) | (b << s & k);
          t = {{V, (int)(m & 0x7FFF)}, {V, (int)(m >> 15 & 0x7FFF)}, {V, (int)(m >> 30)}, {hi ? SS1 : SS0, 0}};
        }
        pc += 4; n++; break;
      }
      case FENCE: t.push_back({NT, 0}); pc += 4; n++; break;
      case ECALL:
        if (a == 1) { t.push_back({BYTE, (int)(b & 511)}); pc += 4; n++; }
        else if (a == 93) { t.push_back({HALT, 0}); halted = true; }
        else return trap(7);
        break;
      case DIV: case DIVU: case REM: case REMU: {
        if (!i.rd) { t.push_back({NT, 0}); pc += 4; n++; break; }
        // the quotient of the sizes, hex digit by hex digit from digit k0 on; k0 from the numbers of hex digits
        bool sg = i.op == DIV || i.op == REM; u32 ua = sg && a >> 31 ? 0u - a : a, ub = sg && b >> 31 ? 0u - b : b;
        u32 q = ub ? ua / ub : 0xFFFFFFFFu; auto dg = [](u32 v) { int d = 0; while (v) d++, v >>= 4; return d; };
        int k0 = b == 0 ? 0 : std::max(0, std::min(8, 7 - dg(a) + dg(sg && b >> 31 ? ~b : b)));
        t.push_back({QS, k0});
        for (int k = k0; k < 8; k++) t.push_back({QD, (int)(k << 4 | (q >> 4 * (7 - k) & 15))});
        if (k0 > 0 && k0 < 9 && (k0 == 8 ? q : q >> 4 * (8 - k0))) t[0].pay = 99;  // a skipped digit that is not 0
        wr(alu(i.op, a, b)); break;
      }
      case MISA: break;
      default: {
        bool im = i.op >= ADDI && i.op <= SRAI;
        wr(alu(i.op, a, im ? (u32)i.imm : b));
      }
    }
    return t;
  }
};
