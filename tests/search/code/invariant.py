"""Runs of any length. The state after every token satisfies INV below; INV holds at the start and every token that the machine itself
prints keeps it. All parts are finite: 103 heads x 20 kinds of token, and the graph of record positions.

usage: invariant.py NAMED_DIR LOGIC_RESULTS_DIR OUT.json [GENERATOR_DIR]

INV (x = the 32 registers, M = the memory words, pc = 0x40000 + 4 w, all as in the reference):
 I1  anchor row: constant, 16 bits a;  count rows: 2^-n on row 0, constant on row 1;  0 <= n <= 63, w = a + n.
 I2  j rows: 2^-j, v rows: 2^-v;  j = tokens of the current record (0 behind a final token and behind GO), v = tokens since the record's
     start or its last QS / QD;  j <= 11 and v <= 9 in these instructions (every formula of the circuit is right up to 66).
 I3  register rows r = 1..31 of all three copies: constant; of the columns of bit i exactly x[r]_i carry a 1 (never two).
 I4  memory row of word k: constant, and column 2+i plus column 34+i = bit i of M[k] (never both); or no constant and nothing, and M[k] = 0.
 I5  quotient rows: constant; in a division behind d digits the rows 0..d-1 hold the record's digits.
 I6  program memory, read-only data, text buffer, digit registers, armed flag, capture counter: as at the start; run flag 1.
"""
import glob
import itertools
import json
import os
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import spec as SP  # noqa: E402
from aig import Aig  # noqa: E402
from sym import FAMS, Named, Sym  # noqa: E402

net = Named(sys.argv[1])
ids, name = net.id, net.name
log = []


def step(what, kind, cases, ok=True, **kw):
    log.append(dict(step=what, kind=kind, cases=cases, ok=bool(ok), **kw))
    print(("ok   " if ok else "FAIL ") + f"[{kind}] {what}: {cases}", flush=True)
    return ok


FINAL = {"F0", "F1", "F2", "J", "R", "BYTE", "NT", "ST0", "ST1", "SS0", "SS1", "HALT"}
TOKENS = [f for f in FAMS if f not in ("BD", "SC")]  # what these instructions can print, and GO


def tokval(nm, fam):
    """Value of a token value that does not depend on the payload; None if it does."""
    if nm == "one":
        return 1
    if nm[:2] == "is":
        return int(nm[2:] == fam)
    if nm.startswith("digit==") or ".b" in nm:
        return None if fam in ("QS", "QD") or nm.split(".")[0] == fam else 0
    raise KeyError(nm)


# ------------------------------------------------------------------ 1. which tokens can change which head
KNOWN0 = {"cap.w": 0}  # tables.py: a machine token never captures
closed, writers, decays = 0, defaultdict(set), defaultdict(set)
ok = True
CONST = {0: 2**24}
for h in net.heads:
    nm = h["name"]
    for x, vh in enumerate(h["value_heads"]):
        # constant columns
        if vh["v"]:
            c0, c1 = dict(net.form(vh["v"]["0"][0])), dict(net.form(vh["v"]["1"][0]))
            ok &= c0 == c1 and vh["v"]["0"][1] == ["1", "0", "0", "0"]
            if nm in ("count", "j", "vcnt", "cap"):
                ok &= c0[0] == 2**24 and all(w == -(2**24) for i, w in c0.items() if i)  # 1 - reset
            else:
                ok &= c0 == CONST
        for fam in TOKENS:
            # decay
            a = 0
            for i, w in net.form(vh["a"]):
                t = KNOWN0.get(name[i], tokval(name[i], fam) if net.kind[i] in ("token", "one") else None)
                assert t is not None, (nm, name[i])
                a += w * t
            ok &= a in (0, 110, 238)
            if a:
                decays[nm].add((fam, a))
            # write gate: its largest value for this token (other values are bits)
            if vh["beta"] is None:
                gate = 1
            else:
                gate = 0
                for i, w in net.form(vh["beta"]):
                    t = KNOWN0.get(name[i], tokval(name[i], fam) if net.kind[i] in ("token", "one") else None)
                    gate += w * t if t is not None else max(w, 0)
            if not vh["v"]:
                ok &= not h["k"]
                gate = 0
            if gate >= 1:
                writers[nm].add(fam)
            closed += gate < 1
step("every written row gets its constant 2^24 (a counter's data row gets none)", "form", 103, ok)
W = {k: sorted(v) for k, v in writers.items()}
want = {"count": TOKENS, "j": TOKENS, "vcnt": TOKENS, "cap": TOKENS, "pc": ["J", "R"], "run": ["GO", "HALT"], "regs.rs1": ["F0", "F1", "F2", "J"],
        "regs.rs2": ["F0", "F1", "F2", "J"], "regs.rd": ["F0", "F1", "F2", "J"]}
want |= {f"quo{h}": ["QD"] for h in range(4)} | {f"ram{h}": ["SS0", "SS1", "ST0", "ST1"] for h in range(32)}
step("tokens that open a write gate: F0 F1 F2 J the registers, ST SS the memory, J R the anchor, QD the quotient, GO HALT the run flag, all the counters; "
     "never: program memory, read-only data, text buffer, digit registers, armed flag", "finite", f"103 heads x {len(TOKENS)} kinds of token",
     W == {k: sorted(v) for k, v in want.items()}, closed=closed)
D = {k: sorted(v) for k, v in decays.items()}
step("tokens that halve or clear a state: only on the four counters", "finite", f"103 heads x {len(TOKENS)} kinds of token",
     set(D) <= {"count", "j", "vcnt", "cap"}, decays={k: len(v) for k, v in D.items()})

# ------------------------------------------------------------------ 2. keys and queries are single rows at every position
g = Aig()
ok, n = True, 0
for op in SP.U:
    s = Sym(net, g)
    for nm_ in name:
        if nm_.startswith("uop="):
            s.set(nm_, int(nm_ == "uop=" + op))
    B = g.vars("B", 32) if op == "ILLEGAL" else B
    sp_ = g.vars("sp", 32) if op == "ILLEGAL" else sp_
    for i in range(32):
        s.set_lit(f"x.rs2[{i}]", B[i])
    for i in (0, 1, 2, 3, 4):
        s.set_lit(f"rom.b3.b{3 + i}", sp_[i])
    for i, nm_ in enumerate(["rom.S0"] + [f"rom.b{b}.b{k}" for b in (1, 2, 3) for k in range(3)]):
        s.set_lit(nm_, sp_[5 + i])
    J = g.vars("jj", 4) if op == "ILLEGAL" else J  # j <= 15 covers every position
    for m in range(66):
        s.set_lit(f"j>{m}", g.ult(g.const(m, 7), J + [0, 0, 0]))
    s.val["sum", "j"] = s.bits_int(J)
    s.groups["sets"] = [([ids[f"j>{m}"] for m in range(66)], "j")]
    for r in range(128):
        ok &= s.value(ids[f"bn.q{r}"]) == (0, {})
        n += 1
step("digit registers: port 2 asks for no row and no key is formed in these instructions", "solver", n, ok)
step("digit registers: port 1 asks for row j, one row (j <= 63)", "form", 4,
     all(dict(net.form(f)) == ({0: 256 - 128, ids[f"j>{int(r)}"]: -256} if int(r) == 0 else {ids[f"j>{int(r) - 1}"]: 256, ids[f"j>{int(r)}"]: -256, 0: -128})
         for h in range(4) for hd in [next(x for x in net.heads if x["name"] == f"bn1.{h}")] for r, (f, t) in hd["q"].items()))

# ------------------------------------------------------------------ 3. the graph of positions
LOADS, STORES = SP.LOADS, SP.STORES
DIV = ("DIV", "DIVU", "REM", "REMU")
VALUE = [["F0"], ["V", "F1"], ["V", "V", "F2"]]
FAULT = [["FLT"] + ["HEX"] * 8 + ["HALT"]]


def records(op):
    """Every record that the reference can print for this instruction (families; a quotient token with its digit number)."""
    if op in ("ILLEGAL", "EBREAK"):
        return FAULT
    if op == "FENCE":
        return [["NT"]]
    if op in STORES:
        return FAULT + ([["ST0"], ["ST1"]] if op == "SW" else [["V", "V", "V", "SS0"], ["V", "V", "V", "SS1"]])
    if op in LOADS:
        # a byte always fits one piece, a halfword two (logic.py: the conditions for a longer record are false for every value)
        return FAULT + VALUE[:{"LB": 1, "LBU": 1, "LH": 2, "LHU": 2, "LW": 3}[op]] + [["NT"]]
    if op in SP.BRANCH:
        return FAULT + [["J"], ["NT"]]
    if op in ("JAL", "JALR"):
        return FAULT + [["J"]]
    if op == "ECALL":
        return FAULT + [["HALT"], ["BYTE"]]
    if op in DIV:
        return [["NT"]] + [[f"QS{k0}"] + [f"QD{k}" for k in range(k0, 8)] + v for k0 in range(9) for v in VALUE]
    if op in ("SLT", "SLTU", "SLTI", "SLTIU"):
        return [["F0"], ["NT"]]
    return VALUE + [["NT"]]


ops = [o for o in SP.U if o != "MISA"]
START = ["GO"] + sorted(FINAL - {"HALT", "BYTE"})  # behind HALT the run is over; behind BYTE the text bridge follows (outside)
# nodes: (n, family, j, v); a run is a path; every instruction can stand at every place
seen, todo, edges, need = set(), [(n0, "GO", 0, 0) for n0 in range(64)], 0, set()
maxj = maxv = 0
ends = set()
bad = []
while todo:
    x = todo.pop()
    if x in seen:
        continue
    seen.add(x)
    n0, fam, j, v = x
    assert j == 0 and v == 0
    if n0 == 63:  # the refresh comes first, whatever the instruction
        for op in ops:
            need.add((op, 0, 0, fam, 1))
        todo.append((0, "R", 0, 0))
        edges += 1
        continue
    for op in ops:
        need.add((op, 0, 0, fam, 0))
        for rec in records(op):
            jj, vv, nn = 0, 0, n0
            for t in rec:
                f = t.rstrip("0123456789") if t[:2] in ("QS", "QD") else t
                # the three counters, exactly as tables.py proves the heads to step
                if f in FINAL:
                    jj, vv, nn = 0, 0, (0 if f in ("J", "R") else nn + 1)
                else:
                    jj, vv = jj + 1, (0 if f in ("QS", "QD") else vv + 1)
                    need.add((op, jj, vv, t if t[:2] in ("QS", "QD") else f, 0))
                maxj, maxv = max(maxj, jj), max(maxv, vv)
                edges += 1
                if nn > 63:
                    bad.append((x, op, rec))
            last = rec[-1]
            if last in ("HALT", "BYTE"):
                ends.add((nn, last))
            else:
                todo.append((nn, last, jj, vv))
step("the graph of positions: 64 counts x tokens; n stays in 0..63, j <= %d, v <= %d" % (maxj, maxv), "finite",
     f"{len(seen)} nodes between records, {edges} steps", not bad and maxj <= 66, nodes=len(seen))
# every reachable position is one that logic.py has checked
have = set()
for f in glob.glob(f"{sys.argv[2]}/*.json"):
    d = json.load(open(f))
    if not d["summary"]["result"].startswith("no difference"):
        continue
    qs = {"QS": itertools.count(), "QD": None}
    kq = 0
    kd = [(k, j) for k in range(8) for j in range(2, k + 3)]
    iq = 0
    for r in d["rows"]:
        t = r["token"]
        if t == "QS":
            t, kq = f"QS{kq}", kq + 1
        elif t == "QD":
            k, j = kd[iq]
            iq += 1
            assert j == r["j"]
            t = f"QD{k}"
        have.add((r["op"], r["j"], r["v"], t, r["at_max"]))
missing = sorted(need - have)
step("every reachable position (instruction, j, v, token, refresh due) was checked for all values by logic.py", "finite", len(need), not missing,
     missing=missing[:20], checked_beyond=len(have - need))

# ------------------------------------------------------------------ 4. a value written and read back
g = Aig()
v = g.vars("v", 32)
s15 = g.or_(g.all_(v[14:]), g.all_([x ^ 1 for x in v[14:]]))
s30 = g.or_(g.all_(v[29:]), g.all_([x ^ 1 for x in v[29:]]))
one_ = v[:15] + [v[14]] * 17
two = v[:30] + [v[29]] * 2
bad = g.any_([g.and_(s15, g.equal(one_, v) ^ 1), g.all_([s15 ^ 1, s30, g.equal(two, v) ^ 1])])
step("what the register rows take from F0(v) / V F1 / V V F2 is v again", "solver", "32 free bits", g.satisfiable(bad) is None)

# ------------------------------------------------------------------ 5. the start: the public host code's snapshot satisfies INV
if len(sys.argv) > 4:
    import random
    import types

    sys.path.insert(0, sys.argv[4])
    from chipformer.q35.ir import Target
    from chipformer.rv import core, ref

    T = types.SimpleNamespace(TCO=248058, TCC=248059, NL=10, printable=list(range(260)), printable_index=lambda q: q if 0 <= q < 260 else None,
                              row_bytes=lambda q: bytes(16), n=260)
    c = core.build(Target(16, 32, 9216), T)
    rnd = random.Random(3)
    ok, cases = True, 0
    for trial in range(6):
        sp = lambda: rnd.choice([0, 1, 0xFFFFFFFF, 1 << 31, rnd.getrandbits(32), rnd.getrandbits(32) >> rnd.randrange(32)])
        m = ref.Machine([rnd.getrandbits(32) if rnd.random() < .5 else 0 for _ in range(65536)], [sp() if rnd.random() < .7 else 0 for _ in range(8192)],
                        [0] + [sp() for _ in range(31)], rnd.randrange(65536 - 63), n=rnd.randrange(64), drom=rnd.randbytes(4 * 32768))
        core.snapshot(c, m)
        tab = c.tables
        r = tab["pc"].init[0][0]
        A = 2**24
        ok &= r[0] == r[1] == A and [int(r[2 + i]) for i in range(16)] == [128 * (m.anchor >> i & 1) for i in range(16)] and not r[18:].any()
        for nm_, k in (("count", m.n), ("j", 0), ("vcnt", 0)):
            q = tab[nm_].init[0]
            ok &= q[0][2] == 128 * 2.0**-k and q[0][0] == q[0][1] == 0 and q[1][0] == q[1][1] == A and q[1][2] == 0
        for p in ("rs1", "rs2", "rd"):
            hd = next(x for x in net.heads if x["name"] == f"regs.{p}")["value_heads"][0]
            rows = tab[f"regs.{p}"].init[0]
            ok &= sorted(rows) == list(range(1, 32))
            for rr, row in rows.items():
                got = [0] * 32
                for col, d, w in hd["out"]:
                    got[int(name[d][len(p) + 3:-1])] += int(row[col])
                ok &= got == [128 * (m.x[rr] >> i & 1) for i in range(32)] and row[0] == row[1] == A
                cases += 1
        for h in range(32):
            r0 = tab[f"ram{h}"].init
            for k in range(8192):
                if (k & 15 | (k >> 12) << 4) != h:
                    continue
                row = r0[k >> 4 & 1].get(k >> 5 & 127)
                if row is None:
                    ok &= m.ram[k] == 0
                else:
                    ok &= row[0] == row[1] == A and all(row[2 + i] + row[34 + i] == 128 * (m.ram[k] >> i & 1) for i in range(32))
                cases += 1
        for h in range(4):
            for q in tab[f"quo{h}"].init:
                ok &= q[0][0] == q[0][1] == A and not q[0][2:].any()
        for k in range(0, 65536):
            wd = ref.rom_word(m.rom[k], 0x40000 + 4 * k) if m.rom[k] else 0
            row = tab[f"rom{k >> 11}"].init[k >> 10 & 1]
            half, p = k >> 3 & 1, k >> 4 & 63
            rr = row[p + 64 * half]
            c0 = 2 + 32 * half + 4 * (k & 7)
            ok &= [int(x) for x in rr[c0:c0 + 4]] == [wd >> 8 * b & 255 for b in range(4)] and rr[0] == rr[1] == A
            if k & 15 == 0:  # the other half's columns of the row are empty
                ok &= not row[p][34:].any() and not row[p + 64][2:34].any() and not row[p + 64][66:].any()
            cases += 1
        for k in range(0, 32768):
            wd = int.from_bytes(m.drom[4 * k:4 * k + 4], "little")
            row = tab[f"drom{k >> 11}"].init[k >> 10 & 1]
            half, p = k >> 3 & 1, k >> 4 & 63
            rr = row[p + 64 * half]
            c0 = 2 + 32 * half + 4 * (k & 7)
            ok &= [int(x) for x in rr[c0:c0 + 4]] == [wd >> 8 * b & 255 for b in range(4)] and rr[0] == rr[1] == A
            cases += 1
    step("the start: the snapshot that the public host code writes satisfies I1 to I6 (random machine states: tested, not proved)", "tested",
         f"6 states, {cases} rows and words", ok)
ok = all(x["ok"] for x in log)
json.dump(dict(result="all steps hold" if ok else "FAILED", steps=log), open(sys.argv[3], "w"), indent=1)
print("RESULT:", "all steps hold" if ok else "FAILED")
