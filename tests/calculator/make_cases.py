"""make_cases.py AUTHOR TOKENIZER OUT [N] [SEED]: the tool calls of the test, as the chat program would put them into the text buffer

AUTHOR: the folder experimental/riscv of the author's repository (its calc.py draws the random expressions and says what Python answers); TOKENIZER: tokenizer.json of the published model.
OUT.cases: number, tab, the rows of the text buffer.  OUT.json: for every number the expression, its kind, and Python's answer (null where the author's program speaks another language than Python)."""
import json
import random
import sys

sys.path.insert(0, sys.argv[1])
from chipformer.rv import bridge, calc  # noqa: E402

T = bridge.Text(sys.argv[2])
N, seed = int(sys.argv[4]) if len(sys.argv) > 4 else 10000, int(sys.argv[5]) if len(sys.argv) > 5 else 0
rng = random.Random(1000 + seed)


def decimal():
    a = str(rng.randint(0, 10 ** rng.randint(1, 7)))
    if rng.random() < 0.7:
        a += "." + str(rng.randint(0, 10 ** rng.randint(1, 5))).rjust(rng.randint(1, 5), "0")
    return ("-" if rng.random() < 0.3 else "") + a


def d(n):
    return str(rng.randint(10 ** (n - 1), 10 ** n - 1))


cases = [("random " + op, e) for op, e in calc.cases(N, seed)]
cases += [("decimals", f"({decimal()}{rng.choice('+-*')}{decimal()}){rng.choice('+-*')}{decimal()}") for _ in range(N // 10)]
# long texts: as many digits as the text buffer takes
for _ in range(N // 50):
    a = rng.randint(1, 61)
    b = rng.randint(1, max(1, 62 - a))
    cases += [("long " + o, f"{d(a)}{o}{d(b)}") for o in ("+", "-", "*", "//", "%", "/")]
    a, b = rng.randint(20, 30), rng.randint(20, 29)
    cases += [("long gcd", f"gcd({d(a)},{d(b)})")]
# numbers of up to 62 digits from short texts
for _ in range(N // 100):
    p, q = rng.choice("2 3 5 6 7 10 11 12 99 123".split()), rng.choice("2 3 5 6 7 10 11 12 98 321".split())
    import math
    m, n = int(rng.uniform(0.5, 1) * 61 / math.log10(int(p))), int(rng.uniform(0.5, 1) * 61 / math.log10(int(q)))
    cases += [("powers", f"gcd({p}**{m}-{rng.randint(0, 9)},{q}**{n}+{rng.randint(0, 9)})"), ("powers", f"{p}**{m}//{q}**{n // 2}"), ("powers", f"{p}**{m}%{q}**{n}"), ("powers", f"{p}**{m // 2}/{q}**{n}"),
              ("powers", f"{p}**{m}+{q}**{n}"), ("powers", f"1/{p}**{m // 2}+1/{q}**{n // 2}"), ("powers", f"{p}**{m // 2}*{q}**{n // 2}")]
edge = """
1 -1 +1 --1 -+-1 0 -0 007 007+1 1+ 1- *1 (1 1) () ( ) 1(2) (1)(2) 1//0 1/0 1%0 0/0 0//0 0%0 0**0 0^0 2^10 2**10 2^3^2 2**3**2 -2**2 (-2)**2 2**-1 (-2)**3 -2^2 10**61 10**62 2**205 2**206 9**64 9**65 9**999 1**999 1**1000
0**999 2**9999 99999999999999999999999999999999999999999999999999999999999999 999999999999999999999999999999999999999999999999999999999999999 99999999999999999999999999999999999999999999999999999999999999+1
-99999999999999999999999999999999999999999999999999999999999999-1 9999999999999999999999999999999*9999999999999999999999999999999 99999999999999999999999999999999*9999999999999999999999999999999 gcd(0,0) gcd(0,5) gcd(5,0) gcd(-12,18)
gcd(12,-18) gcd(-12,-18) gcd(12) gcd(12,18,24) gcd() gcd(,) gcd(12;18) gcd12,18) gcd(1/2,3) gcd(gcd(12,18),4) 1,2 (1,2) 7//2 -7//2 7//-2 -7//-2 7%3 -7%3 7%-3 -7%-3 7/3 -7/3 7/-3 -7/-3 6/3 6/4 1/3+1/6 1/3-1/3 1/3*3 1/3/3
1/2//1 1/2%1 (1/2)**2 2**(1/2) 1/(1/3) 1/(1/3-1/3) 0.1+0.2 0.1*0.1 1.50 1.0 0.0 -0.5 .5 5. 1.5.2 1.5/2 1/0.5 1.5//1 1.5%1 1.5**2 1.5+1/2 1e5 0x10 1_000 1,000 12a a 1+a 1++1 1+-1 1--1 1-+1 2*-3 2*+3 2**+3 2//-3 1+2*3 (1+2)*3 1-2-3 1-(2-3)
100//7//2 100//(7//2) 2*3%4 2+3%4 ((((((((((1)))))))))) (((((((((((((((1))))))))))))))) ((((((((((((((((1)))))))))))))))) 1+(2+(3+(4+(5+(6+7))))) 1+(2+(3+(4+(5+(6+(7+8)))))) 1+(2+(3+(4+(5+(6+(7+(8+9)))))))
1/2+(1/3+(1/5+1/7)) 1/2+(1/3+(1/5+(1/7+1/11))) -(-(-(1))) +-+-1 123456789*987654321 999999999999*999999999999 1000000007**6 1-1 5-7 0-0 0*-5 -5*0 0/5 0//-5 0%-5 1//3 1%3 -1//3 -1%3 10//10 10%10 10/10 1<2 1=1 1! sqrt(4) pi %5 //5 **2
12345678901234567890123456789012//98765432109876543210987654321 1.2345678901234567890123456789*1.2345678901234567890123456789 0.00000000000000000001*0.00000000000000000001 9.99+0.01 100.0 100.10 3*0.5 -0.0 0.5-0.5 12.5-0.5
""".split()
edge += ["", " ", "1 + 2", " 1+2 ", "1 2", "1 +", "( 1 + 2 ) * 3", "gcd( 12 , 18 )", "gcd (12,18)", "g cd(12,18)", "2 * * 3", "7 / / 2", "1\n+2", "1+\n2", "1<2+3", "a>b", "7\t+1", "1\u00d72", "\uff11+1", "2\u00b2", "1;2", "'1'", "\"1\"",
         "+".join(["1"] * 31), "+".join(["1"] * 33), "+".join(["1"] * 60), "-" * 14 + "1", "-" * 15 + "1", "-" * 16 + "1", "-" * 40 + "1", "1" + "0" * 61, "1" + "0" * 62, "0" * 64, "0" * 62 + "1", "0" * 70, "9" * 31 + "+" + "9" * 31, "9" * 31 + "*" + "9" * 31,
         "1" * 90, "*".join(["99"] * 20), "/".join(["99"] * 20), "(" * 12 + "1" + ")" * 12, "1/7+1/11+1/13+1/17+1/19+1/23", "1/3**30+1/2**50", "(2**100+1)/(3**60+1)", "gcd(2**200-1,2**150-1)", "gcd(3**129,2**205)"]
cases += [("edge", e) for e in edge]

with open(sys.argv[3] + ".cases", "w") as f:
    info = []
    for i, (kind, e) in enumerate(cases):
        ids = T.encode(f"<tool_call>\n<function=calc>\n<parameter=expression>\n{e}\n</parameter>\n</function>\n</tool_call>")
        assert ids[0] == T.TCO and ids[-1] == T.TCC and T.TCO not in ids[1:] and T.TCC not in ids[:-1], e
        f.write(f"{i}\t" + "".join(T.row_bytes(q).hex() for q in ids[1:-1]) + "\n")
        try:
            want = calc.expected(e)
        except Exception as x:  # texts that Python reads in its own way
            want = None
        info.append({"kind": kind, "text": e, "tokens": len(ids) - 2, "python": want})
json.dump(info, open(sys.argv[3] + ".json", "w"))
print(len(cases), "calls")
