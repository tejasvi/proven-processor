"""The SHA-256 program of the theorem, checked from outside: my own assembler turns its text into words; the words and constants that Lean holds; my own emulator runs them on messages, against hashlib; the
numbers in the tokens of its records, read by my own decoder, end with the digest.   usage: python3 -I sha_check.py RUN_CODE_DIR sha256.s Program.lean COUNT OUT_MESSAGES"""
import hashlib, random, re, sys
sys.path.insert(0, sys.argv[1])
import emu
REG = {n: i for i, n in enumerate("zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6".split())}
ins, lab = [], {}
for l in open(sys.argv[2]):
    l = l.split("#")[0].strip()
    if not l:
        continue
    if ":" in l:
        a, l = l.split(":")
        lab[a.strip()] = len(ins)
    ins.append(l.replace(",", " ").split())
num = lambda s: int(s, 0)
words = []
for i, t in enumerate(ins):
    op, a = t[0], t[1:]
    if op in ("lw", "lbu", "sw"):
        o, b = re.match(r"(-?\w+)\((\w+)\)", a[1]).groups()
        words.append(emu.asm(op, REG[a[0]], num(o), REG[b]))
    elif op == "lui":
        words.append(emu.asm(op, REG[a[0]], num(a[1])))
    elif op == "bne":
        words.append(emu.asm(op, REG[a[0]], REG[a[1]], 4 * (lab[a[2]] - i)))
    elif op == "ebreak":
        words.append(emu.asm(op))
    elif op in emu.F3R:
        words.append(emu.asm(op, REG[a[0]], REG[a[1]], REG[a[2]]))
    else:
        words.append(emu.asm(op, REG[a[0]], REG[a[1]], num(a[2])))
src = open(sys.argv[3]).read()
lean = [int(x, 16) for x in re.findall(r"^  (0x[0-9a-f]{8})", src[src.index("def program"):], re.M)]
print("instructions in the text", len(ins), "words in Lean", len(lean), "equal:", words == lean)
pr = [p for p in range(2, 312) if all(p % q for q in range(2, p))]


def root(n, k):
    lo, hi = 0, 1 << 41
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (m, hi) if m ** k <= n << 32 * k else (lo, m)
    return lo % 2 ** 32


const = [root(p, 3) for p in pr[:64]] + [root(p, 2) for p in pr[:8]]
spec = open(sys.argv[3].replace("Program", "Spec")).read()
held = [int(x, 16) for x in re.findall(r"0x[0-9a-f]{8}", spec[spec.index("def K"):spec.index("/-! ## Padding")])]
print("constants of the standard (roots of primes, my own) as in Spec.lean:", const == held, "; `constants` in Program.lean:", re.findall(r"def constants[^\n]*\n?[^\n]*", src)[:1])
R = random.Random(20270101)
msgs = [bytes(R.randrange(256) for _ in range(n)) for n in range(56)] + [bytes(R.randrange(256) for _ in range(R.randrange(56))) for _ in range(int(sys.argv[4]))] + [b"", b"abc", b"\0" * 55, b"\xff" * 55]
bad = 0
steps, toks = set(), []
for m in msgs:
    b = m + b"\x80" + bytes(55 - len(m)) + (8 * len(m)).to_bytes(8, "big")
    ram = {i: int.from_bytes(b[4 * i:4 * i + 4], "little") for i in range(16)}
    ram.update({i: R.getrandbits(32) for i in range(16, 200)})                       # other memory and registers: anything
    e = emu.Emu({i: w for i, w in enumerate(words)}, [ram.get(i, 0) for i in range(8192)], {i: c for i, c in enumerate(const)}, {}, [0] + [R.getrandbits(32) for _ in range(31)], 0x40000, 0)
    n, t = 0, []
    while e.end is None:
        r = e.record()
        n += emu.tname(r[0])[0] != "R" and e.end is None
        t += r
    steps.add(n)
    toks.append(len(t))
    d = [int.from_bytes(hashlib.sha256(m).digest()[4 * i:4 * i + 4], "big") for i in range(8)]
    # the numbers in the tokens
    out, p = [], []
    for x in t:
        name = emu.tname(x)
        f, v = name.split("(")[0], int(name.split("(")[1][:-1]) if "(" in name else 0
        if f == "V":
            p.append(v)
            continue
        if f == "F0":
            out.append(emu.sx(v, 15) % 2 ** 32)
        elif f == "F1":
            out.append(emu.sx(p[0] + (v << 15), 30) % 2 ** 32)
        elif f == "F2":
            out.append((p[0] + (p[1] << 15) + (v << 30)) % 2 ** 32)
        p = []
    bad += not (e.x[10:18] == d and out[-8:] == d and e.end == "ebreak" and e.pc == 0x4021C)
print("messages", len(msgs), "wrong digests, numbers or ends:", bad, "; instructions before ebreak", steps, "; tokens", min(toks), "to", max(toks), "(the theorem: at most 61,540)")
long = [bytes(R.randrange(256) for _ in range(n)) for n in range(56, 260)] + [bytes(R.randrange(256) for _ in range(R.randrange(260, 1200))) for _ in range(60)]
with open(sys.argv[5], "w") as f:
    for m in msgs + long:
        f.write((m.hex() or "-") + " " + hashlib.sha256(m).hexdigest() + "\n")
print("messages written for the test of Spec.lean:", len(msgs) + len(long), "longest", max(map(len, long)))
