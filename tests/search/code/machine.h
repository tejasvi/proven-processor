// The published circuit as a machine: put a state into its rows, feed a token, read the predicted next token.
#pragma once
#include "exact.h"
#include "isa.h"

struct Machine {
  const Circuit& c; State s;
  int hreg[3], hpc, hcnt, hj, hv, hquo[4], hrun, harm, hcap, hrom[32], hram[32], hdrom[16], htext, hbn[2][4];
  int regcol[3][32], code[21];
  const double KAP = std::ldexp(1.0, -20);
  explicit Machine(const Circuit& c_) : c(c_), s(c_) {
    const char* p[3] = {"rs1", "rs2", "rd"};
    for (int k = 0; k < 3; k++) {
      hreg[k] = c.head(std::string("regs.") + p[k]);
      for (int i = 0; i < 32; i++) {
        regcol[k][i] = -1; int d = c.id.at(std::string("x.") + p[k] + "[" + std::to_string(i) + "]");
        for (auto& o : c.heads[hreg[k]].vh[0].out) if (o.id == d && regcol[k][i] < 0) regcol[k][i] = o.col;
        if (regcol[k][i] < 0) die("register column");
      }
    }
    hpc = c.head("pc"); hcnt = c.head("count"); hj = c.head("j"); hv = c.head("vcnt"); hrun = c.head("run"); harm = c.head("arm"); hcap = c.head("cap"); htext = c.head("tbuf");
    for (int i = 0; i < 4; i++) { hquo[i] = c.head("quo" + std::to_string(i)); for (int q = 0; q < 2; q++) hbn[q][i] = c.head("bn" + std::to_string(q + 1) + "." + std::to_string(i)); }
    for (int i = 0; i < 32; i++) { hrom[i] = c.head("rom" + std::to_string(i)); hram[i] = c.head("ram" + std::to_string(i)); }
    for (int i = 0; i < 16; i++) hdrom[i] = c.head("drom" + std::to_string(i));
    for (int i = 0; i < 21; i++) code[i] = c.id.at("code" + std::to_string(i));
  }
  double* row(int h, int vh, int r) { return &s.S[h][vh][128 * r]; }
  static void con(double* r) { r[0] = r[1] = 16777216.0; }
  void bits(double* r, int col, int n, u32 v) { for (int i = 0; i < n; i++) r[col + i] = (v >> i & 1) ? 128.0 : 0.0; }
  void set_reg(int r, u32 v) { if (!r) return; for (int k = 0; k < 3; k++) { double* t = row(hreg[k], 0, r); memset(t, 0, 1024); con(t); for (int i = 0; i < 32; i++) if (v >> i & 1) t[regcol[k][i]] = 128; } }
  void counter(int h, int k) { double* t = row(h, 0, 0); memset(t, 0, 2048); t[2] = std::ldexp(128.0, -k); con(t + 128); }
  void set_pc(u32 anchor, int n) { double* t = row(hpc, 0, 0); memset(t, 0, 1024); con(t); bits(t, 2, 16, anchor); counter(hcnt, n); counter(hj, 0); counter(hv, 0); }
  void set_code(u32 w, u32 word) { int half = w >> 3 & 1; double* t = row(hrom[w >> 11], w >> 10 & 1, (w >> 4 & 63) + 64 * half); con(t); for (int b = 0; b < 4; b++) t[2 + 32 * half + 4 * (w & 7) + b] = word >> 8 * b & 255; }
  void set_rodata(u32 w, u32 word) { int half = w >> 3 & 1; double* t = row(hdrom[w >> 11], w >> 10 & 1, (w >> 4 & 63) + 64 * half); con(t); for (int b = 0; b < 4; b++) t[2 + 32 * half + 4 * (w & 7) + b] = word >> 8 * b & 255; }
  void set_ram(u32 w, u32 v) { double* t = row(hram[(w & 15) | (w >> 12) << 4], w >> 4 & 1, w >> 5 & 127); memset(t, 0, 1024); con(t); bits(t, 2, 32, v); }
  void set_text(u32 w, u32 v) { int r = w >> 2; if (r < 1 || r > 80) return; int hi = w >> 1 & 1; double* t = row(htext, hi, r); double* u = row(htext, 1 - hi, r); con(t); con(u); bits(t, 2 + 32 * (w & 1), 32, v); }
  void rest(int run) {  // the remaining heads: quotient rows, digit registers, run / armed flags
    for (int i = 0; i < 4; i++) for (int k = 0; k < 2; k++) { double* t = row(hquo[i], k, 0); memset(t, 0, 1024); con(t); for (int q = 0; q < 2; q++) for (int r = 0; r < 128; r++) { t = row(hbn[q][i], k, r); memset(t, 0, 1024); con(t); } }
    for (int h : {hrun, harm}) { double* t = row(h, 0, 0); memset(t, 0, 1024); if (run) con(t); }
    double* t = row(hcap, 0, 0); memset(t, 0, 2048);
  }
  Tok feed(Tok k) {  // one position: the token's values, all layers, the predicted next token
    for (auto& v : s.x) v = 0;
    s.x[0] = 1;
    static const int width[] = {15, 15, 15, 2, 16, 16, 9, 3, 4, 4, 7, 8};
    int fam = k.fam;
    if (fam > SC) die("only machine tokens here");
    for (auto& t : c.tok) {
      double v = 0;
      if (t.kind == "fam") v = t.p == fam;
      else if (t.kind == "pay") v = t.p == fam && (k.pay >> t.q & 1);
      else if (t.kind == "digit") v = (fam == QS && k.pay == t.p) || (fam == QD && (k.pay >> 4) == t.p - 1);
      else if (t.kind == "code") v = 128.0 * (2 * ((t.p < 5 ? fam >> t.p : (fam < NT ? k.pay : 0) >> (t.p - 5)) & 1) - 1);
      else if (t.kind == "mu") v = 1;
      else if (t.kind == "tau") v = -1;
      s.x[t.id] = v;
    }
    (void)width;
    s.step();
    int f = 0, p = 0;
    for (int i = 0; i < 21; i++) { double v = s.x[code[i]]; if (v != KAP && v != -KAP) return {-1, i}; if (v > 0) { if (i < 5) f |= 1 << i; else p |= 1 << (i - 5); } }
    if (f > QTEXT) return {-1, 100 + f};
    return {f, p};
  }
};
