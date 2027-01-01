# The calculator in plain RISC-V instructions

The calculator that comes with the model keeps its numbers in eight registers of 128 decimal digits inside the processor and works on them with six instructions that RISC-V does not have. These are 1,080 of its 3,305 instruction words, and the official RISC-V model calls every one of them illegal. `out/calc-bridge-plain.elf` is the same calculator without them. It has 2,734 instruction words, all from RV32I, M and Zba, and makes two kinds of calls, print and stop. In 13,323 test calls it printed exactly what the original prints, and it needs about twice as many of the machine's tokens.

One file differs. The author's `calc.c` is used unchanged, and so are the start code, the system calls and the memory map. The six instructions stand in the header `bn.h`; ours has the same functions written with loads, stores and arithmetic, for instance `v = *d + *s * m + c; c = v / 10; *d = v - c * 10;` for one digit of a product.

## Making it

`bash build.sh SOURCE out`, where SOURCE is the folder `experimental/riscv` of github.com/divagr18/qwenputer at commit 0cab57038a8b218dabe481f994174c3437405e3d (MIT licence). The compiler is the one the author used: gcc-riscv64-unknown-elf 13.2.0-11ubuntu1+12 with picolibc 1.8.6-2, both packages of Ubuntu 24.04, options `-march=rv32im_zba -mabi=ilp32 -O2`. Two builds gave the same bytes (sha256 184606c42816b94c0272ddac1fa86f7e0d6188874bd0f583aebd4ebe33d9f702). With the author's own script and this compiler the original comes out as it is published, except for 12 bytes that name temporary files.

`python3 words.py out/calc-bridge-plain.elf` lists the instruction words by kind and checks that the program lies inside the three memories and that no jump leaves it. The text of a tool call is read from 0x8010 on, as in the original.

## Tests

| calls | number | compared with the original | compared with Python |
|---|---|---|---|
| random expressions as the author's tests draw them, ten kinds | 10,000 | equal | equal, or refused by both calculators with "too complex" (104) or "too long" (6) |
| decimals | 1,000 | equal | equal |
| the longest texts that fit the buffer, in seven kinds | 1,400 | equal | equal |
| short texts with values of up to 62 digits, such as `gcd(2**199-9,7**63+4)` | 700 | equal | equal |
| edge cases: empty and broken texts, blanks, leading zeros, division by 0, 62 and 63 digits, deep brackets | 223 | equal | 22 differ, by the calculator's own rules: it reads `007` as 7 and refuses `10**61`, because a product in between would have 63 digits |

All 13,323 calls were run twice, each from a fresh start and all of them as one conversation. No run read or wrote outside the memories. 600 calls were run on two more emulators, one of ours and the author's reference machine; output, instructions and tokens were the same (`emu.c`, `cross.py`, `check.py`, `results/check.txt`).

In the author's chat program on an NVIDIA L4, unchanged and with this calculator as `--firmware`, ten questions gave ten right answers. Every token of the machine was the one the reference machine expects, and the text of each conversation was the same as with the original calculator, letter by letter (`chat_ten.py`, `results/chat_plain.json`, `results/chat_original.json`).

| question | answer | machine tokens, original | plain |
|---|---|---|---|
| 123456789 * 987654321 | 121932631112635269 | 2,430 | 5,613 |
| 17 + 25 | 42 | 1,749 | 3,091 |
| 1000 - 1 | 999 | 1,819 | 3,206 |
| 98765432109876543210 // 12345678901 | 8000000073 | 3,102 | 5,904 |
| 2 ** 100 | 1267650600228229401496703205376 | 4,106 | 14,074 |
| gcd(123456789012, 987654321098) | 2 | 6,063 | 12,121 |
| 84 / 18 + 5 / 6 | 11/2 | 7,730 | 14,220 |
| 1.25 * -3.5 + 0.1 | -4.275 | 2,996 | 4,956 |
| (12345 * 678 - 9) % 1001 | 540 | 3,444 | 6,518 |
| 7 / 0 | error | 1,765 | 2,998 |

## Tokens, and the limit of 60,000

Over the 10,000 random calls the plain calculator needs 9,385 machine tokens on average and the original 4,144. The chat program stops after 60,000 machine tokens in one answer, all calls of the answer together. A single call passes this limit only in these cases:

- chains of fractions: 8 of the 1,000 random ones, such as `513/991*551/((-8)/5)*21*(-18)/(-655)` with 71,590, and `1/7+1/11+1/13+1/17+1/19+1/23` with 78,889;
- a fraction whose two numbers have about 56 digits or more together (up to 75,222), and, rarely, the greatest common divisor of two numbers of 29 digits (61,113 once in 200 calls);
- divisions, fractions and common divisors of powers with about 50 digits or more, up to 206,365.

The original stays below the limit in all of these calls; its largest is 57,010, for `99/99/.../99` with twenty numbers.

What costs most in the long calls is division one decimal digit at a time. Keeping four digits in a word and leaving `calc.c` as it is did not help (`tried/bn4.h`: the same answers, 10 to 20 percent more tokens for fractions), because `calc.c` asks for single digits all the time. Unrolled loops save 8 percent. A plain calculator that is clearly faster needs new number functions in `calc.c`: numbers as words of four digits, and a division that finds four digits of the quotient at once. I estimate that a common divisor of two 62-digit numbers would then take about 35,000 tokens instead of 206,000, fewer than the original needs.
