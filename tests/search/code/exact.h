// The named circuit in exact arithmetic. Every sum and product is done in double and must be exact: the processor's "inexact" flag is
// tested (the thermometer units of the counters are exempt, see README). Rules: max(x, 0) for the activation, write gate 0 or 1,
// decay 1, 1/2 or 0, a read divided by its constant part.
#pragma once
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>

struct Form { int n; std::vector<int> id; std::vector<double> w; };
struct Chan { int row; int form; double tap[4]; int hist; };  // hist: index of its history (-1: only tap 0)
struct VHead { std::vector<Chan> v; int a, beta; std::vector<std::pair<int, int>> z; struct O { int col, id; double w; int zi; };
               std::vector<O> out; };
struct Head { int sub; std::string name, rows; std::vector<Chan> q, k; std::vector<VHead> vh; };
struct Unit { int out; double co; int a, b, counter; };
struct Sub { int kind, head, first, count; };  // kind 0: a head; 1: units first .. first+count-1
struct TokVal { int id; std::string kind; int p, q; };

[[noreturn]] inline void die(const std::string& s) { fprintf(stderr, "STOP: %s\n", s.c_str()); exit(3); }

struct Circuit {
  int n_val = 0, n_hist = 0;
  std::vector<std::string> name;
  std::map<std::string, int> id;
  std::vector<Form> forms;
  std::vector<TokVal> tok;
  std::vector<Head> heads;
  std::vector<Unit> units;
  std::vector<Sub> subs;
  std::map<std::string, int> head_id;
  int head(const std::string& s) const { auto i = head_id.find(s); if (i == head_id.end()) die("no head " + s); return i->second; }
  void read_chans(FILE* f, std::vector<Chan>& c) {
    int n; if (fscanf(f, "%d", &n) != 1) die("channels");
    c.resize(n);
    for (auto& x : c) {
      if (fscanf(f, "%d %d %lf %lf %lf %lf", &x.row, &x.form, x.tap, x.tap + 1, x.tap + 2, x.tap + 3) != 6) die("channel");
      x.hist = (x.tap[1] != 0 || x.tap[2] != 0 || x.tap[3] != 0) ? n_hist++ : -1;
    }
  }
  explicit Circuit(const char* path) {
    FILE* f = fopen(path, "r"); if (!f) die("cannot open the circuit");
    char w[256], w2[256]; int n;
    if (fscanf(f, "%s %d", w, &n_val) != 2) die("header");
    for (int i = 0; i < n_val; i++) { if (fscanf(f, "%s", w) != 1) die("name"); name.push_back(w); id[w] = i; }
    if (fscanf(f, "%s %d", w, &n) != 2) die("forms");
    forms.resize(n);
    for (auto& x : forms) {
      if (fscanf(f, "%d", &x.n) != 1) die("form");
      x.id.resize(x.n); x.w.resize(x.n);
      for (int i = 0; i < x.n; i++) if (fscanf(f, "%d %lf", &x.id[i], &x.w[i]) != 2) die("form");
    }
    if (fscanf(f, "%s %d", w, &n) != 2) die("token values");
    tok.resize(n);
    for (auto& t : tok) { if (fscanf(f, "%d %s %d %d", &t.id, w, &t.p, &t.q) != 4) die("token value"); t.kind = w; }
    while (fscanf(f, "%s", w) == 1 && strcmp(w, "END")) {
      if (!strcmp(w, "HEAD")) {
        Head h; int nv;
        if (fscanf(f, "%d %s %s %d", &h.sub, w, w2, &nv) != 4) die("head");
        h.name = w; h.rows = w2;
        read_chans(f, h.q); read_chans(f, h.k);
        h.vh.resize(nv);
        for (auto& v : h.vh) {
          read_chans(f, v.v);
          if (fscanf(f, "%d %d", &v.a, &v.beta) != 2) die("a beta");
          if (fscanf(f, "%d", &n) != 1) die("z");
          v.z.resize(n);
          for (auto& z : v.z) if (fscanf(f, "%d %d", &z.first, &z.second) != 2) die("z");
          if (fscanf(f, "%d", &n) != 1) die("out");
          v.out.resize(n);
          for (auto& o : v.out) {
            if (fscanf(f, "%d %d %lf", &o.col, &o.id, &o.w) != 3) die("out");
            o.zi = -1;
            for (size_t i = 0; i < v.z.size(); i++) if (v.z[i].first == o.col) o.zi = (int)i;
            if (o.zi < 0) die("output column without a gate");
          }
        }
        head_id[h.name] = (int)heads.size();
        subs.push_back({0, (int)heads.size(), 0, 0});
        heads.push_back(h);
      } else if (!strcmp(w, "FFN")) {
        int s; if (fscanf(f, "%d %d", &s, &n) != 2) die("ffn");
        subs.push_back({1, s, (int)units.size(), n});
        for (int i = 0; i < n; i++) { Unit u; if (fscanf(f, "%d %lf %d %d %d", &u.out, &u.co, &u.a, &u.b, &u.counter) != 5) die("unit"); units.push_back(u); }
      } else die(std::string("unknown record ") + w);
    }
    fclose(f);
  }
};

struct State {  // rows of every value head, and the last three values of every channel with a time tap
  const Circuit& c;
  std::vector<std::vector<std::vector<double>>> S;  // [head][value head][row * 128 + col]
  std::vector<double> hist;
  std::vector<double> x, delta;
  bool check = true;
  std::vector<char>* active = nullptr;  // units with a positive gate so far
  explicit State(const Circuit& c_) : c(c_) {
    S.resize(c.heads.size());
    for (size_t h = 0; h < S.size(); h++) S[h].assign(c.heads[h].vh.size(), std::vector<double>(128 * 128, 0.0));
    hist.assign(4 * c.n_hist + 4, 0.0); x.assign(c.n_val, 0.0); delta.assign(c.n_val, 0.0);
  }
  double ev(int f) const { const Form& F = c.forms[f]; double s = 0; for (int i = 0; i < F.n; i++) s += F.w[i] * x[F.id[i]]; return s; }
  double chan(const Chan& k) {
    double p = ev(k.form);
    if (k.hist < 0) return std::fmax(k.tap[0] * p, 0.0);
    double* h = &hist[4 * k.hist];
    double s = k.tap[0] * p + k.tap[1] * h[0] + k.tap[2] * h[1] + k.tap[3] * h[2];
    h[2] = h[1]; h[1] = h[0]; h[0] = p;
    return std::fmax(s, 0.0);
  }
  void head(int hi) {
    const Head& h = c.heads[hi];
    int key = -1, nq = 0, qr[4]; double qv = 0;
    for (auto& k : h.q) { double v = chan(k); if (v > 0) { if (nq >= 2) die("more than two query rows in " + h.name); if (nq && v != qv) die("unequal query"); qv = v; qr[nq++] = k.row; } }
    for (auto& k : h.k) { double v = chan(k); if (v > 0) { if (key >= 0) die("two keys at once in " + h.name); if (v != 128) die("key size in " + h.name); key = k.row; } }
    for (size_t vi = 0; vi < h.vh.size(); vi++) {
      const VHead& v = h.vh[vi];
      auto& T = S[hi][vi];
      double val[128];
      if (!v.v.empty()) { memset(val, 0, sizeof val); for (auto& k : v.v) val[k.row] = chan(k); }
      double a = ev(v.a);
      if (a == 238) std::fill(T.begin(), T.end(), 0.0);
      else if (a == 110) { for (int r = 0; r < 2; r++) for (int i = 0; i < 128; i++) T[128 * r + i] *= 0.5; }  // counters use rows 0, 1
      else if (a != 0) die("decay selector in " + h.name);
      double beta = v.beta < 0 ? 1 : ev(v.beta);
      if (!(beta == 1 || (beta <= 0 && beta == std::floor(beta)))) die("write gate in " + h.name);
      if (key >= 0 && beta == 1) {
        if (check) for (int i = 0; i < 128; i++) if (!(i < 2 ? (val[i] == 0 || val[i] == 16777216.0) : (val[i] == 0 || val[i] == 128))) die("written value in " + h.name);
        memcpy(&T[128 * key], val, sizeof val);
      }
      if (!nq) continue;
      double o[128];
      for (int i = 0; i < 128; i++) { o[i] = 0; for (int r = 0; r < nq; r++) o[i] += T[128 * qr[r] + i]; }
      double ref = o[0];
      if (o[1] != ref) die("constant columns differ in " + h.name);
      if (ref == 0) { for (int i = 2; i < 128; i++) if (o[i] != 0) die("read without constant in " + h.name); continue; }
      double zz[128];
      for (size_t i = 0; i < v.z.size(); i++) zz[i] = std::fmax(ev(v.z[i].second), 0.0);
      for (auto& u : v.out) if (zz[u.zi] != 0 && o[u.col] != 0) x[u.id] += u.w * (o[u.col] * 8 / ref) * zz[u.zi];
    }
  }
  void units(int first, int count) {
    bool inexact = false;
    for (int i = first; i < first + count; i++) {
      const Unit& u = c.units[i];
      if (u.counter) { inexact |= std::fetestexcept(FE_INEXACT) != 0; }
      double b = ev(u.b);
      if (b > 0) { delta[u.out] += u.co * ev(u.a) * b; if (active) (*active)[i] = 1; }
      if (u.counter) std::feclearexcept(FE_INEXACT);
    }
    for (int i = first; i < first + count; i++) { const Unit& u = c.units[i]; if (delta[u.out] != 0) { x[u.out] += delta[u.out]; delta[u.out] = 0; } }
    if (inexact) std::feraiseexcept(FE_INEXACT);
  }
  // one position: x must hold the token values (and 0 elsewhere)
  void step() {
    std::feclearexcept(FE_INEXACT);
    for (auto& s : c.subs) { if (s.kind == 0) head(s.head); else units(s.first, s.count); }
    if (check && std::fetestexcept(FE_INEXACT)) die("an inexact operation");
  }
};
