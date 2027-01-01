"""random_calls.py AUTHOR TOKENIZER EMU FIRMWARE N SEED     random tool calls: what the program prints against the rule that it is to follow

The rule, written down here on its own: the expression is the text behind the second '>' up to the next '<'; it has to end inside the 80 rows of the buffer.  If it is numbers of decimal digits with a plus sign between each two,
with blanks and line ends around the numbers only, the answer is their sum, else `error`.  EMU is the emulator of the plain calculator's tests (emu.c).  The calls are cut into tokens by the model's own tokenizer."""
import collections
import random
import re
import subprocess
import sys

sys.path.insert(0, sys.argv[1])
from chipformer.rv import bridge as BR  # noqa: E402

T = BR.Text(sys.argv[2])
emu, firmware, N, rng = sys.argv[3], sys.argv[4], int(sys.argv[5]), random.Random(int(sys.argv[6]))
HEAD, TAIL = "\n<function=calc>\n<parameter=expression>\n", "\n</parameter>\n</function>\n"


def rows(text):
    """the rows 1 to 80 of the text buffer: the first 16 bytes of each token; the last row takes every further token"""
    r = [T.row_bytes(q) for q in T.encode(text)]
    return r if len(r) <= 80 else r[:79] + r[-1:], len(r)


def rule(r):
    t = b"".join(x.rstrip(b"\0") for x in r).decode("latin1")
    m = re.match(r"[^>]*>[^>]*>([^<]*)<", t)
    return str(sum(int(x) for x in m[1].split("+"))) if m and re.fullmatch(r"[ \n]*[0-9]+[ \n]*(\+[ \n]*[0-9]+[ \n]*)*", m[1]) else "error"


def number():
    k = rng.random()
    return str(rng.randrange(10)) if k < 0.2 else "9" * rng.randrange(1, 30) if k < 0.27 else "0" * rng.randrange(1, 4) + str(rng.randrange(1000)) if k < 0.33 else str(rng.randrange(10 ** rng.randrange(1, 31)))


def plain():
    n, limit = rng.choice((1, 2, 2, 3, 4, 5, 8, 12, 20, 29)), rng.choice((20, 40, 57, 58, 66, 67))
    sep = rng.choice((" + ", " + ", "+", "+", " +", "+ ", "\n+\n", "  +   "))
    t = number()
    for _ in range(n - 1):
        u = t + sep + number()
        if len(u.replace(" +", "+")) > limit:
            break
        t = u
    return t


def spoil(t):
    for _ in range(rng.choice((1, 1, 1, 2, 3))):
        i = rng.randrange(len(t) + 1)
        c = rng.choice("0123456789++  \n\n-*/.,()e=<>%x\u00b2\u0661\u20ac\t\r_")
        t = rng.choice((t[:i] + c + t[i:], t[:i] + t[i + 1:], t[:i] + c + t[i + 1:]))
    return t


def case():
    """(kind, text of the call)"""
    k = rng.random()
    if k < 0.45:
        return "a plain sum", HEAD + plain() + TAIL
    if k < 0.75:
        return "a spoilt sum", HEAD + spoil(plain()) + TAIL
    if k < 0.85:
        return "a spoilt frame", spoil(HEAD) + plain() + spoil(TAIL)
    if k < 0.92:
        return "a long text", HEAD + "+".join(number() for _ in range(rng.randrange(3, 40))) + TAIL
    if k < 0.96:
        return "another frame", rng.choice(("", HEAD, "<a>", "<a><b>", "<a>\n<b>\n", ">>", "> >")) + plain() + rng.choice(("", TAIL, "<", "</b>", "\n"))
    return "any tokens", "".join(T.bytes[rng.randrange(248000)].decode("utf-8", "replace") for _ in range(rng.randrange(0, 100)))


cases = [case() for _ in range(N)]
data, want, size = [], [], []
for i, (_, t) in enumerate(cases):
    r, n = rows(t)
    data.append(f"{i}\t" + "".join(x.hex() for x in r) + "\n")
    want.append(rule(r))
    size.append(n)
FRAME = [10, 256, 10], [10, 257, 10, 258, 10, 10, 259, 10]
for mode in ("fresh", "chain"):
    out = subprocess.run([emu, firmware, mode], input="".join(data), capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(out) == N, (mode, len(out))
    bad, count, most, low = [], collections.Counter(), 0, 1 << 30
    for i, l in enumerate(out):
        f = l.split("\t")
        p = [int(f[1][k:k + 4], 16) for k in range(0, len(f[1]), 4)]
        a = "".join(map(chr, p[3:-8])) if p[:3] == FRAME[0] and p[-8:] == FRAME[1] else f"another frame: {p}"
        count[cases[i][0], "error" if want[i] == "error" else "sum"] += 1
        most = max(most, int(f[4]))
        if a != want[i] or f[7] != "-":
            bad.append((cases[i], want[i], a, f[7]))
    print(f"{mode}: {N} calls, {len(bad)} not as the rule says; at most {most} tokens of the processor in a call")
    for b in bad[:5]:
        print("   ", b)
for k, v in sorted(count.items()):
    print(f"  {k[0]:16s} {k[1]:6s} {v}")
print(f"  calls of more than 80 tokens: {sum(n > 80 for n in size)}, of these with a sum as the answer: {sum(n > 80 and w != 'error' for n, w in zip(size, want))}; longest right answer {max(len(w) for w in want)} digits")
if len(sys.argv) > 7:                                                 # the first calls once more on the author's reference machine, as one conversation
    from chipformer.rv import elf, ref
    m = ref.Machine.from_program(elf.program(firmware))
    BR.park(m)
    s, same = BR.Session(T, m), 0
    K = int(sys.argv[7])
    for i, (_, t) in enumerate(cases[:K]):
        s.qwen([T.TCO] + T.encode(t) + [T.TCC])
        same += T.decode_bytes(s.runs[-1]).decode("utf-8", "replace") == f"\n<tool_response>\n{want[i]}\n</tool_response>\n<think>\n\n</think>\n\n"
    print(f"reference machine: {same} of {K} calls with the same text")
