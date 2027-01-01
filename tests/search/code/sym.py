"""The named circuit on symbolic inputs, without any assumption on what a unit "means".

A value is a linear form  c0 + sum c_i * x_i  with exact coefficients over 0/1 functions x_i (literals of an and-inverter graph).
A unit adds coef * a * max(b, 0). Units of a node whose b have the same direction, b = b0 + k * s with s = sum d_i x_i (d_i integers),
are taken together: their sum is a function f(s) on the finitely many integers s, tabulated exactly, and turned into a decision
graph over the partial sums of s. So every step is exact for every 0/1 assignment of the x_i.
If a node's sum has several terms, the solver proves that it is 0 or 1 for all inputs ("obligation") and a single literal takes
its place; if it is not, the sum is kept as it is.
"""
import json
import re
from collections import defaultdict
from fractions import Fraction
from math import gcd

from aig import Aig


def num(s):
    f = Fraction(s)
    return f.numerator if f.denominator == 1 else f


def tidy(x):
    return x.numerator if isinstance(x, Fraction) and x.denominator == 1 else x


class Named:
    def __init__(self, d):
        self.name, self.kind, self.id = ["one"], ["one"], {"one": 0}
        for ln in open(f"{d}/values.tsv").read().split("\n")[2:]:
            if ln:
                i, nm, kind, *_ = ln.split("\t")
                assert int(i) == len(self.name)
                self.name.append(nm)
                self.kind.append(kind)
                self.id[nm] = int(i)
        self.defs, self.adds, self.sub = defaultdict(list), defaultdict(list), {}
        forms = {}

        def form(s):
            if s not in forms:
                forms[s] = tuple((int(t.split(":")[0]), num(t.split(":")[1])) for t in s.split())
            return forms[s]

        for ln in open(f"{d}/units.tsv").read().split("\n")[1:]:
            if ln:
                L, u, node, role, o, co, a, b = ln.split("\t")
                if role in ("def", "add"):
                    (self.defs if role == "def" else self.adds)[int(o)].append((num(co), form(a), form(b), int(L), int(u)))
                    self.sub[int(o)] = 2 * int(L) + 2
        self.heads = [json.loads(ln) for ln in open(f"{d}/heads.jsonl")]
        self.form = form
        self.layout = json.load(open(f"{d}/layout.json"))


def depends(net, start):
    """Ids of all values that depend on one of the values in `start`."""
    dep = set(start)
    for i in range(len(net.name)):
        if i in net.defs and i not in dep:
            if any(x in dep for _, fa, fb, *_ in net.defs[i] for x, _ in fa + fb):
                dep.add(i)
    return dep


class Sym:
    """One evaluation of the circuit with given source values."""

    def __init__(self, net, g=None):
        self.net = net
        self.g = g or Aig()
        self.val = {0: (1, {})}  # id -> (constant, {literal: coefficient}); literals are even (positive phase)
        self.oblig = []          # (what, literal that must be unsatisfiable)
        self.checked = {}
        self.used_units = 0
        self.groups = {}
        self.assume = []         # literals that hold by the scenario

    # ------------------------------------------------------------- linear forms
    @staticmethod
    def add_lit(d, lit, w):
        """Add w * literal to the form d; returns the constant this brings."""
        if lit == 0:
            return 0
        if lit == 1:
            return w
        c = 0
        if lit & 1:
            lit, w, c = lit ^ 1, -w, w
        x = d.get(lit, 0) + w
        if x:
            d[lit] = x
        else:
            d.pop(lit, None)
        return c

    def bit(self, lit):
        d = {}
        c = self.add_lit(d, lit, 1)
        return c, d

    def bits_int(self, lits, scale=1):
        d, c = {}, 0
        for i, x in enumerate(lits):
            c += self.add_lit(d, x, scale * (1 << i))
        return tidy(c), d

    def set(self, name, v):
        """Give a source value: a number, or (constant, form)."""
        self.val[self.net.id[name]] = v if isinstance(v, tuple) else (v, {})

    def set_lit(self, name, lit):
        self.val[self.net.id[name]] = self.bit(lit)

    def lin(self, form):
        c, d = 0, {}
        ids = dict(form)
        for members, key in self.groups.get("sets", ()):  # sums that occur as a whole and are 0 or 1
            if all(m in ids for m in members):
                w = ids[members[0]]
                if all(ids[m] == w for m in members):
                    for m in members:
                        del ids[m]
                    k, e = self.group_value(members, key)
                    c += w * k
                    for x, y in e.items():
                        c += self.add_lit(d, x, w * y)
        for i, w in ids.items():
            k, e = self.value(i)
            c += w * k
            for x, y in e.items():
                z = d.get(x, 0) + w * y
                if z:
                    d[x] = z
                else:
                    d.pop(x, None)
        c = tidy(c)
        return c, {k: tidy(x) for k, x in d.items()}

    def group_value(self, members, key):
        k = ("sum", key)
        if k not in self.val:
            c, d = 0, {}
            for m in members:
                a, e = self.value(m)
                c += a
                for x, y in e.items():
                    d[x] = d.get(x, 0) + y
            self.val[k] = self.as_bit((c, {x: y for x, y in d.items() if y}), key)
        return self.val[k]

    # ------------------------------------------------------------- functions of an integer sum
    def table_lit(self, terms, pred, lo):
        """The literal [pred(s)] for s = sum d * x over terms [(literal, d)]; pred is a list of 0/1 starting at s = lo."""
        g = self.g
        terms = sorted(terms, key=lambda t: (-abs(t[1]), t[0]))
        n = len(terms)
        rlo, rhi = [0] * (n + 1), [0] * (n + 1)
        for i in range(n - 1, -1, -1):
            d = terms[i][1]
            rlo[i], rhi[i] = rlo[i + 1] + min(d, 0), rhi[i + 1] + max(d, 0)
        # end of the run of equal values that starts at each position
        end = [0] * len(pred)
        for i in range(len(pred) - 1, -1, -1):
            end[i] = end[i + 1] if i + 1 < len(pred) and pred[i + 1] == pred[i] else i
        memo = {}

        def rec(i, p):
            a, b = p + rlo[i] - lo, p + rhi[i] - lo
            if end[a] >= b:
                return pred[a]
            k = (i, p)
            if k in memo:
                return memo[k]
            x, d = terms[i]
            r = memo[k] = g.ite(x, rec(i + 1, p + d), rec(i + 1, p))
            return r

        return rec(0, 0)

    def fn_of_sum(self, terms, f, lo):
        """The form of f(s): f = exact table from s = lo on."""
        vals = sorted(set(f))
        c, d = vals[0], {}
        for a, b in zip(vals, vals[1:]):
            lit = self.table_lit(terms, [int(x >= b) for x in f], lo)
            c += self.add_lit(d, lit, b - a)
        return c, d

    # ------------------------------------------------------------- nodes
    def times(self, a, b):
        c, d = a[0] * b[0], {}
        for x, w in a[1].items():
            if b[0]:
                c += self.add_lit(d, x, w * b[0])
            for y, u in b[1].items():
                c += self.add_lit(d, self.g.and_(x, y), w * u)
        if a[0]:
            for y, u in b[1].items():
                c += self.add_lit(d, y, a[0] * u)
        return c, d

    def units(self, units):
        """Exact sum of the units as a form."""
        c, d = 0, {}
        groups = {}

        def plus(v, w=1):
            nonlocal c
            c += w * v[0]
            for x, y in v[1].items():
                c += self.add_lit(d, x, w * y)

        for co, fa, fb, *_ in units:
            b0, b = self.lin(fb)
            if not b:
                if b0 > 0:
                    plus(self.lin(fa), co * b0)
                continue
            hi = b0 + sum(w for w in b.values() if w > 0)
            if hi <= 0:
                continue
            a = self.lin(fa)
            if not a[1] and not a[0]:
                continue
            items = sorted(b.items())
            fr = [w for _, w in items]
            den = 1
            for w in fr:
                if isinstance(w, Fraction):
                    den = den * w.denominator // gcd(den, w.denominator)
            iw = [int(w * den) for w in fr] if den != 1 else [int(w) for w in fr]
            q = 0
            for w in iw:
                q = gcd(q, w)
            if iw[0] < 0:
                q = -q
            direction = tuple((x, w // q) for (x, _), w in zip(items, iw))
            groups.setdefault((a[0], tuple(sorted(a[1].items())), direction), []).append((co, b0, tidy(Fraction(q, den))))
            self.used_units += 1
        for (a0, a1, direction), us in groups.items():
            lo = sum(w for _, w in direction if w < 0)
            hi = sum(w for _, w in direction if w > 0)
            assert hi - lo < 100000
            tab = [0] * (hi - lo + 1)
            for co, b0, k in us:
                y = b0 + k * lo
                for i in range(hi - lo + 1):
                    if y > 0:
                        tab[i] += co * y
                    y += k
            tab = [tidy(x) for x in tab]
            if len(tab) > 2 and tab[1] != tab[0] and all(y - x == tab[1] - tab[0] for x, y in zip(tab, tab[1:])):
                k = tab[1] - tab[0]  # the whole table is a straight line: keep the sum itself
                v = (tab[0] - k * lo, {x: k * w for x, w in direction})
            else:
                v = self.fn_of_sum(direction, tab, lo)
            plus(self.times((a0, dict(a1)), v))
        return tidy(c), {k: tidy(x) for k, x in d.items()}

    def unsat(self, lit, what):
        """Record and discharge the obligation that `lit` is never true."""
        if lit == 0:
            return True
        if lit not in self.checked:
            self.checked[lit] = self.g.satisfiable(lit, *self.assume) is None
        if self.checked[lit]:
            self.oblig.append((what, lit))
        return self.checked[lit]

    def as_bit(self, v, what):
        """If the form is 0 or 1 for all inputs, a single literal for it; else the form unchanged (or with constant terms folded)."""
        c, d = v
        if not d or (len(d) == 1 and (c, next(iter(d.values()))) in ((0, 1), (1, -1))):
            return v
        if any(isinstance(w, Fraction) for w in d.values()) or isinstance(c, Fraction):
            return v
        if max(abs(w) for w in d.values()) == 1 and len(d) > 1:
            r = self.one_literal(c, d, what)
            if r is not None:
                return r
        if len(d) > 200 or sum(abs(w) for w in d.values()) > 4000:
            return v
        # terms that never fire, or always do (proved by the solver), go away; then once more
        e = {}
        for x, w in d.items():
            if self.unsat(x, what + ": a term never fires"):
                continue
            if self.unsat(x ^ 1, what + ": a term always fires"):
                c += w
                continue
            e[x] = w
        if len(e) == len(d) or not e or max(abs(w) for w in e.values()) > 1:
            return c, e
        if len(e) == 1:
            return c, e
        return self.one_literal(c, e, what) or (c, e)

    def one_literal(self, c, d, what):
        """c + sum of +-literals as one literal, if the solver proves that it is always 0 or 1; else None."""
        g = self.g
        pos, neg = [x for x, w in d.items() if w > 0], [x for x, w in d.items() if w < 0]
        lo, hi = c + sum(d[x] for x in neg), c + sum(d[x] for x in pos)
        terms = list(d.items())
        if not neg and c == 0:
            bad = g.any_([g.and_(pos[i], pos[j]) for i in range(len(pos)) for j in range(i)])
            cand = g.any_(pos)
        elif not pos and c == 1:
            bad = g.any_([g.and_(neg[i], neg[j]) for i in range(len(neg)) for j in range(i)])
            cand = g.any_(neg) ^ 1
        else:
            bad = self.table_lit(terms, [int(c + s not in (0, 1)) for s in range(lo - c, hi - c + 1)], lo - c)
            one = self.table_lit(terms, [int(c + s == 1) for s in range(lo - c, hi - c + 1)], lo - c)
            cand = g.and_(g.any_(pos), g.any_(neg) ^ 1) if c == 0 else one
            if cand != one and not self.unsat(g.xor(cand, one), what + ": form of the literal"):
                cand = one
        return self.bit(cand) if self.unsat(bad, what + ": 0 or 1") else None

    def equals(self, v, b):
        """The literal "the form has the value b"."""
        c, d = v
        den = 1
        for w in [c, b, *d.values()]:
            if isinstance(w, Fraction):
                den = den * w.denominator // gcd(den, w.denominator)
        t = [(x, int(w * den)) for x, w in d.items()]
        lo, hi = sum(w for _, w in t if w < 0), sum(w for _, w in t if w > 0)
        c, b = int(c * den), int(b * den)
        return self.table_lit(t, [int(c + k == b) for k in range(lo, hi + 1)], lo)

    def value(self, i):
        if i not in self.val:
            us = self.net.defs.get(i)
            if us is None:
                raise KeyError(f"source value {self.net.name[i]} is not given")
            # inputs first (no deep recursion)
            stack = [i]
            while stack:
                k = stack[-1]
                if k in self.val:
                    stack.pop()
                    continue
                need = set()
                for _, fa, fb, *_ in self.net.defs[k]:
                    for x, _ in fa + fb:
                        if x not in self.val:
                            if x not in self.net.defs:
                                raise KeyError(f"source value {self.net.name[x]} is not given (needed by {self.net.name[k]})")
                            need.add(x)
                if need:
                    stack += need
                    continue
                self.val[k] = self.as_bit(self.units(self.net.defs[k]), self.net.name[k])
                stack.pop()
        return self.val[i]

    def lit(self, name):
        """The value as a single literal (it must be one)."""
        c, d = self.value(self.net.id[name])
        if not d:
            assert c in (0, 1), (name, c)
            return int(c)
        (x, w), = d.items()
        if (c, w) == (0, 1):
            return x
        assert (c, w) == (1, -1), (name, c, w)
        return x ^ 1

    def final(self, name):
        """A token value with everything that units add to it (the exit)."""
        i = self.net.id[name]
        c, d = self.val[i]
        d = dict(d)
        for co, fa, fb, *_ in self.net.adds[i]:
            pass
        k, e = self.units(self.net.adds[i])
        c += k
        for x, y in e.items():
            c += self.add_lit(d, x, y)
        return tidy(c), {x: tidy(y) for x, y in d.items()}


TOK = re.compile(r"(\w+)\.b(\d+)$")
FAMS = "V F0 F1 F2 J R BYTE FLT HEX QS QD BD NT ST0 ST1 SS0 SS1 HALT GO SC".split()
WIDTH = dict(V=15, F0=15, F1=15, F2=2, J=16, R=16, BYTE=9, FLT=3, HEX=4, QS=4, QD=7, BD=8)
OUT = FAMS + ["Q"]


def set_token(s, fam, pay=()):
    """The token values of a machine token: family, payload as literals (missing bits 0)."""
    net = s.net
    pay = list(pay) + [0] * (16 - len(pay))
    fid = FAMS.index(fam)
    g = s.g
    for i, nm in enumerate(net.name):
        if net.kind[i] != "token" or "[" in nm:
            continue
        m = TOK.match(nm)
        if nm[:2] == "is" and nm[2:] in FAMS:
            s.set(nm, int(nm[2:] == fam))
        elif m and m[1] in WIDTH:
            s.set_lit(nm, pay[int(m[2])] if m[1] == fam else 0)
        elif nm.startswith("digit=="):
            k = int(nm[7:])
            x = 0
            if fam == "QS":
                x = g.all_([b if k >> i & 1 else b ^ 1 for i, b in enumerate(pay[:4])])
            elif fam == "QD" and k > 0:
                x = g.all_([b if (k - 1) >> i & 1 else b ^ 1 for i, b in enumerate(pay[4:7])])
            s.set_lit(nm, x)
        elif nm.startswith("code"):
            b = int(nm[4:])
            x = (fid >> b & 1) if b < 5 else pay[b - 5]
            c, d = s.bit(x)
            s.val[net.id[nm]] = (256 * c - 128, {k: 256 * w for k, w in d.items()})
        elif nm in ("is_text", "isTCO", "isTCC") or nm.startswith("tb"):
            s.set(nm, 0)
        elif nm == "mu":
            s.set(nm, 1)
        elif nm == "tau":
            s.set(nm, -1)
        else:
            raise KeyError(nm)


def set_counters(s, j, v):
    """j tokens in the record so far, v since the last quotient token."""
    s.set("j[2]", num(Fraction(1, 1 << j)) if j else 0)
    s.set("vcnt[2]", num(Fraction(1, 1 << v)) if v else 0)


