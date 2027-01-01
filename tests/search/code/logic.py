"""Every instruction: for all values of the registers, the immediate, the program counter and the memory word that is read, the
predicted next token is the one of the record that the manual's semantics gives, at every position of the record.

MUL.. and DIV..: the 64 result bits of the multiplier, the signed quotient, the first digit's index k0 and the next quotient digit q
are free here; muldiv.py proves what they are.

usage: logic.py NAMED_DIR OUT_DIR [OP ...]
"""
import json
import os
import sys
import time
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import spec as SP  # noqa: E402
from aig import Aig  # noqa: E402
from sym import OUT, WIDTH, Named, Sym, depends, num, set_counters, set_token  # noqa: E402

START = "F0 F1 F2 J R NT ST0 ST1 SS0 SS1 GO".split()  # the token before the first token of a record
FINAL = set("F0 F1 F2 NT J R ST0 ST1 SS0 SS1 HALT BYTE".split())
DIV = ("DIV", "DIVU", "REM", "REMU")
KAPPA = Fraction(1, 1 << 20)


class Scene:
    """One instruction with free operands."""

    def __init__(self, net, op):
        g = self.g = Aig()
        self.net, self.op = net, op
        self.f = {"rd": g.vars("rd", 5), "rs1": g.vars("rs1", 5), "rs2": g.vars("rs2", 5), "imm12": g.vars("imm12", 12),
                  "imm20": g.vars("imm20", 20), "immb": g.vars("immb", 12), "immj": g.vars("immj", 20)}
        self.w = g.vars("w", 16)
        self.A, self.B, self.C = g.vars("A", 32), g.vars("B", 32), g.vars("C", 32)
        self.ram, self.ro, self.text = g.vars("ram", 32), g.vars("ro", 32), g.vars("text", 32)
        self.quo = g.vars("quo", 32)
        self.arm = g.var("arm")
        self.bn = {p: [g.vars(f"bn{p}.{r}", 4) for r in range(8)] for p in (1, 2)}
        self.pc = [0, 0] + self.w + [1] + [0] * 13
        self.w1 = g.add(self.w + [0], [0] * 17, 1)[0]
        self.fields = SP.rom_fields(g, op, self.f, self.pc) if op in SP.U and op != "MISA" else None
        st = {"a": self.A, "b": self.C if op in SP.STORES else self.B, "pc": self.pc, "ram": self.ram, "rodata": self.ro,
              "text": self.text}
        self.state = st
        self.memo, self.shared, self.oblig = {}, {}, []
        # values that depend on the token or on the counters are computed anew at every position, all others once
        moving = [i for i, k in enumerate(net.kind) if k == "token" and "[" not in net.name[i]] + [net.id[x] for x in
                                                                                                 ("j[2]", "vcnt[2]", "n>62")]
        moving += [net.id[f"div.neg{m}"] for m in range(1, 16)]
        self.moving = net.moving = getattr(net, "moving", None) or depends(net, moving)
        # results of the multiplier and the divider: free bits here. That they are always 0 or 1 is part of muldiv.py.
        self.cut = {f"mul.r{i}": g.var(f"mul.r[{i}]") for i in range(64)}
        self.cut |= {f"div.qs{i}": g.var(f"div.qs[{i}]") for i in range(32)}
        # the 15 comparison signs of the divider: any sequence with at most one change (muldiv.py proves this for ALL inputs, also
        # when the instruction is no division: the predicted quotient digit is read from them as a sum with signs)
        t, up = g.vars("div.turn", 4), g.var("div.up")
        self.cut |= {f"div.neg{m}": g.xor(up, g.ult(t, g.const(m, 4))) for m in range(1, 16)}
        # where a division's next digit is due: neg_m = [m > q], q the quotient digit (muldiv.py)
        self.q = t
        self.due = {f"div.neg{m}": g.ult(t, g.const(m, 4)) for m in range(1, 16)}
        self.cut |= {f"div.k0.b{i}": g.var(f"div.k0[{i}]") for i in range(4)}
        # results of the digit-file part (the machine's own long-number instructions): free bits, 0 or 1 by ranges.py
        for nm in ("bn.dig", "bn.car", "bn.d"):
            self.cut |= {f"{nm}{i}": g.var(f"{nm}[{i}]") for i in range(4)}
        self.cut |= {nm: g.var(nm) for nm in ("bn.lt", "bn.eq", "bn.isdig")}
        # what holds for register slots in a real state: x0 is 0, equal slots hold equal values (used only to pick a real example)
        rd_, r1_, r2_, _ = self.fields["slots"]
        zero = lambda x: g.all_([y ^ 1 for y in x])
        same = lambda x, y, u, v: g.or_(g.equal(x, y) ^ 1, g.equal(u, v))
        self.real = g.all_([g.or_(zero(x) ^ 1, zero(v)) for x, v in ((rd_, self.C), (r1_, self.A), (r2_, self.B))]
                           + [same(rd_, r1_, self.C, self.A), same(rd_, r2_, self.C, self.B), same(r1_, r2_, self.A, self.B)])
        cut = lambda pre, n: [self.cut[f"{pre}{i}"] for i in range(n)]
        if op in SP.MULDIV:
            self.k0 = cut("div.k0.b", 4)
            v = {"MUL": cut("mul.r", 32), "DIV": cut("div.qs", 32), "DIVU": cut("div.qs", 32), "REM": cut("mul.r", 32),
                 "REMU": cut("mul.r", 32)}.get(op, cut("mul.r", 64)[32:])
            self.rec = SP.Record()
            SP.value_record(g, self.rec, 1, self.fields["rdnz"], v)
        else:
            self.rec = SP.record(g, op, self.fields, st)

    def sources(self, fam, pay, j, v, at_max=0):
        """A fresh evaluation at a position: token, counters, and what the table heads deliver."""
        g = self.g
        s = Sym(self.net, g)
        s.checked, s.oblig = self.memo, self.oblig
        s.val.update(self.shared)
        ids = self.net.id
        s.groups["sets"] = [([ids[f"rd={r}"] for r in range(1, 32)], "rd is not x0")]
        set_token(s, fam, pay)
        set_counters(s, j, v)
        for i in range(16):
            s.set_lit(f"w.b{i}", self.w[i])
        for i in range(17):
            s.set_lit(f"w+1.b{i}", self.w1[i])
        s.set("n>62", at_max)
        rd, rs1, rs2, sp = self.fields["slots"]
        code = g.const(SP.U[self.op], 7)
        for i, bits in enumerate((code + [sp[0]], sp[1:4] + list(rd), sp[4:7] + list(rs1), sp[7:10] + list(rs2))):
            s.set(f"rom.b[{i}]", s.bits_int(bits, Fraction(1, 256)))
        for nm, x in (("x.rs1", self.A), ("x.rs2", self.B), ("x.rd", self.C), ("mem", self.ram), ("tmem", self.text),
                      ("quo", self.quo)):
            for i in range(32):
                s.set_lit(f"{nm}[{i}]", x[i])
        for k in range(4):
            s.set(f"drom.b[{k}]", s.bits_int(self.ro[8 * k:8 * k + 8], Fraction(1, 256)))
        for p in (1, 2):
            for r in range(8):
                for b in range(4):
                    s.set_lit(f"bn{p}.r{r}[{b}]", self.bn[p][r][b])
        due = self.op in DIV and any(s.val[ids[f"digit=={k}"]] == (1, {}) for k in range(8))
        for nm, x in (self.cut | (self.due if due else {})).items():
            s.set_lit(nm, x)
        s.set("run[2]", 1)
        s.set_lit("arm[2]", self.arm)
        return s

    def code(self, s):
        """The 21 bits of the predicted token's code as literals (None where the value is not +-2^-20)."""
        out = []
        self.last = s
        for i in range(21):
            c, d = s.final(f"code{i}")
            v = (num((Fraction(c) / KAPPA + 1) / 2), {x: num(Fraction(w) / KAPPA / 2) for x, w in d.items()})
            v = s.as_bit(v, f"code{i}")
            if not v[1]:
                out.append(int(v[0]) if v[0] in (0, 1) else None)
            elif len(v[1]) == 1 and (v[0], *v[1].values()) in ((0, 1), (1, -1)):
                (x, w), = v[1].items()
                out.append(x if w == 1 else x ^ 1)
            else:  # not a bit for every input: the literals "it is 0" and "it is 1"
                out.append((s.equals(v, 0), s.equals(v, 1)))
        for i, v in s.val.items():
            if i not in self.moving and i not in self.shared:
                self.shared[i] = v
        return out

    def compare(self, code, cases):
        """Literals that are true exactly when a required token differs from the predicted one."""
        g, bad = self.g, []
        for cond, fam, pay in cases:
            want = g.const(OUT.index(fam), 5) + pay + [0] * (16 - len(pay))
            diff = g.any_([1 if x is None else g.ite(y, x[1], x[0]) ^ 1 if isinstance(x, tuple) else g.xor(x, y) for x, y in zip(code, want)])
            bad.append((fam, g.and_(cond, diff)))
        return bad


def positions(op, sc):
    """(j, tokens since the last quotient token, token's family, its payload, refresh due, the cases that the next token must follow)."""
    g, rec = sc.g, sc.rec
    pay = lambda tag, fam: g.vars(f"tok{tag}{fam}", WIDTH.get(fam, 0))
    for fam in START:  # the token before the record's first
        for at_max in (0, 1):
            cases = rec.at[0]
            if op in DIV:
                rdnz = sc.fields["rdnz"]
                cases = [(rdnz, "QS", sc.k0), (rdnz ^ 1, "NT", [])]
            yield 0, 0, fam, pay(0, fam), at_max, [(1, "R", sc.w)] if at_max else cases
    if op not in DIV:
        for j in sorted(rec.at):
            if j:
                for fam in sorted({f for _, f, _ in rec.at[j - 1]} - FINAL):
                    yield j, j, fam, pay(j, fam), 0, rec.at[j]
        return
    # a division's record: QS(k0), QD(k0..7), then the value; the instruction has rd != x0 there
    d = g.vars("digit", 4)
    some = lambda cs: [(c, f, p) for c, f, p in cs if f != "NT"]
    for k in range(9):  # behind QS(k): digit k is due, or the value if k = 8
        yield 1, 0, "QS", g.const(k, 4), 0, some(rec.at[0]) if k == 8 else [(1, "QD", sc.q + g.const(k, 3))]
    for k in range(8):  # behind digit k, the (k - k0 + 1)-th of the record
        for j in range(2, k + 3):
            yield j, 0, "QD", d + g.const(k, 3), 0, some(rec.at[0]) if k == 7 else [(1, "QD", sc.q + g.const(k + 1, 3))]
    for v in (1, 2):  # behind the value's first and second piece
        for j in range(1 + v, 10 + v):
            yield j, v, "V", pay(f"{j}v{v}", "V"), 0, rec.at[v]


def head_inputs(sc, s):
    """What the memory and register heads take from this instruction: the address, the store data and the link. Literals that are true
    exactly when one of them is not a bit or not the required one."""
    g, op = sc.g, sc.op
    bad = []

    def is_bit(nm, want):
        c, d = s.value(s.net.id[nm])
        if not d and c in (0, 1):
            x = int(c)
        elif len(d) == 1 and (c, *d.values()) in ((0, 1), (1, -1)):
            (x, w), = d.items()
            x ^= w < 0
        else:
            is0, is1 = s.equals((c, d), 0), s.equals((c, d), 1)
            bad.append((f"{nm} is not the required bit", g.or_(is0, is1) ^ 1 if want is None else g.ite(want, is1, is0) ^ 1))
            return
        if want is not None:
            bad.append((nm, g.xor(x, want)))

    ea = sc.state["ea"] if op in SP.LOADS + SP.STORES else None
    for i in range(32):
        is_bit(f"add.r{i}", ea[i] if ea else None)
        if i < 16:
            is_bit(f"bn.ea.r{i}", 0)
        is_bit(f"sd.b{i}", sc.C[i])  # (the token here is not V)
    pc4 = g.add(sc.pc, g.const(4, 32))[0]
    for i in range(2, 20):
        is_bit(f"link.b{i}", pc4[i] if op in ("JAL", "JALR") else 0)
    if op in ("JAL", "JALR"):
        bad.append(("link bits that no value holds are 0", g.any_(pc4[:2] + pc4[20:])))
    return bad


def run(net, op, out, quiet=False):
    t0 = time.time()
    sc = Scene(net, op)
    g = sc.g
    rows, goals, units = [], [], 0
    for j, v, fam, pay, at_max, cases in positions(op, sc):
        if True:
            s = sc.sources(fam, pay, j, v, at_max)
            code = sc.code(s)
            if not rows:  # once: these do not depend on the position
                for what, bad in head_inputs(sc, s):
                    m = g.satisfiable(bad) if bad else None
                    goals.append(bad)
                    if m is not None:
                        rows.append(dict(op=op, j=j, v=v, token=fam, at_max=at_max, want=what, result="difference", real=g.satisfiable(bad, sc.real)
                                         is not None, inputs=ints(g.satisfiable(bad, sc.real) or m), got=what))
            res = []
            for want, bad in sc.compare(code, cases):
                m = g.satisfiable(bad) if bad else None
                res.append((want, m is None))
                goals.append(bad)
                if m is not None:
                    ea = []
                    for i in range(32):  # the address that the memory heads see (the adder's output, whatever the instruction)
                        try:
                            ea.append(s.lit(f"add.r{i}"))
                        except (AssertionError, KeyError, ValueError):
                            ea = None
                            break
                    real = sc.real
                    if ea:
                        row = ea[4:11]
                        there = g.all_([ea[15]] + [x ^ 1 for x in ea[11:15]] + [g.any_(row), g.ult(row, g.const(81, 7))])
                        real = g.and_(real, g.or_(there, g.all_([x ^ 1 for x in sc.text])))
                    m2 = g.satisfiable(bad, real)  # prefer an example that a real state can hold
                    m, real = m2 or m, m2 is not None
                    if ea:
                        m = dict(m)
                        for i, x in enumerate(g.evaluate(ea, m)):
                            m[f"address[{i}]"] = x
                    rows.append(dict(op=op, j=j, v=v, token=fam, at_max=at_max, want=want, result="difference", real=real, inputs=ints(m),
                                     got=[None if x is None or isinstance(x, tuple) else g.evaluate([x], m)[0] for x in code]))
            units += s.used_units
            rows.append(dict(op=op, j=j, v=v, token=fam, at_max=at_max, tokens_checked=[w for w, _ in res], result="no difference" if all(k for _, k in res)
                             else "difference", obligations=len(sc.oblig), no_bit=[i for i, x in enumerate(code) if x is None or isinstance(x, tuple)]))
    goals = sorted({x for x in goals + [x for _, x in sc.oblig] if x})
    if goals and not quiet:
        g.dimacs(goals, f"{out}/{op}.cnf", f"{op}: some obligation fails or some predicted token differs")
    ok = all(r["result"] == "no difference" for r in rows)
    summary = dict(op=op, result="no difference for any value" if ok else "DIFFERENCE", positions=sum("obligations" in r for r in rows),
                   goals=len(goals), and_gates=len(g.l), solver_calls=g.calls, units_evaluated=units, seconds=round(time.time() - t0, 1))
    if quiet:
        return ok, rows, sc
    with open(f"{out}/{op}.json", "w") as fh:
        json.dump(dict(summary=summary, rows=rows), fh, indent=1)
    print(json.dumps(summary), flush=True)
    return ok


def ints(m):
    """Inputs grouped to integers."""
    v = {}
    for k, b in m.items():
        if "[" in k:
            n, i = k[:-1].rsplit("[", 1)
            v[n] = v.get(n, 0) | b << int(i)
        else:
            v[k] = b
    return {k: hex(x) for k, x in sorted(v.items())}


if __name__ == "__main__":
    net = Named(sys.argv[1])
    os.makedirs(sys.argv[2], exist_ok=True)
    ops = sys.argv[3:] or [o for o in SP.U if o != "MISA"]
    bad = [op for op in ops if not run(net, op, sys.argv[2])]
    print("DIFFERENCES in", bad if bad else "none")
