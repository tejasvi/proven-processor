# The author's chat program beside the exact interpreter

**Question.** In a real conversation the language model writes the text and calls the calculator, and the processor in the first eleven layers answers, all in one stream of tokens. Does the machine do there, at every position, what its stored numbers say in exact
arithmetic?

**What ran.** The author's chat program `chipformer/rv/chat.py` (github.com/divagr18/qwenputer, commit 0cab5703), unchanged, in its two ways: by default with a compact copy of the eleven layers, and with `--slow` through the library's own layers. With it the published
model and the calculator that comes with it. NVIDIA L4, PyTorch 2.9.1, transformers 5.27.1, `--max-new 4000`. `chat_test.py` asks 25 questions and notes the 1,408 machine columns behind the eleventh layer at every position, and with `--slow`, for every token of the answer, behind each of the eleven.
Then the exact interpreter reads the same tokens from the same start, and every number is compared, bit for bit. In all 25 conversations the language model calls the calculator, in 8 of them more than once.

**Result: no difference.**

| conversations | default: number | calls | positions | tokens from the code columns | `--slow`: number | calls | positions | tokens from the code columns |
|---|---|---|---|---|---|---|---|---|
| one short calculation | 10 | 10 | 40,033 | 35,407 | 10 | 10 | 40,033 | 35,407 |
| two or three calls asked for | 4 | 9 | 22,346 | 20,248 | 4 | 9 | 22,346 | 20,248 |
| long texts | 4 | 22 | 139,577 | 131,579 | 4 | 9 | 36,320 | 32,371 |
| other signs than digits | 7 | 8 | 18,050 | 14,353 | 7 | 8 | 18,050 | 14,353 |
| **all** | 25 | 49 | 220,006 | 201,587 | 25 | 36 | 116,749 | 102,379 |

- **Numbers.** Behind the eleventh layer 324,382,080 numbers were compared in the default way (the chat program runs the prompt twice, and both runs count) and 164,382,592 with `--slow`; behind each of the eleven layers, `--slow`, 1,647,458,560. None differs.
- **Next token.** Where the machine's 21 code columns are not 0, the next token is the one that they spell: at all 201,587 such positions in the default way and all 102,379 with `--slow`. Everywhere else (8,038 and 3,988 positions) the next token is a text
  token that the language model chose. Behind the last token of the prompt, where the chat program does not look at them, the code columns are 0. Both ways gave the same tokens.
- **Other signs than digits:** `12 plus 30`, `sqrt(2) + pi`, `3 × 4 ÷ 2`, `zwölf * 2 €`, `1,000 + 2_000`, `12 + 🙂`, `7 ^ 2 & 3 | 1`. The calculator answers "error"; the machine reads them as exactly as digits.
- **Long runs.** One answer reached the chat program's limit of 60,000 machine tokens, with 16 calls. Another needed 56,331 for a single call. With `--slow` we stopped an answer after 9,000 machine tokens.
- **Long calls.** A call may have more text tokens than the 80 places of the text buffer. In the longest one, with 171, a mark that is halved at every token falls below 2^-126, the smallest ordinary number of both formats. 5,626 results in two conversations did so. The card still agrees with
  the interpreter, which rounds such numbers as the standard IEEE 754 asks, behind each of the eleven layers. And it does not matter what a chip makes of them: with 0, 2^-126 or -2^-126 in the place of each, no number behind the eleventh layer changes (`chat_small.py`, 74,886 positions).

**The same with the calculator that the theorem covers**, made of ordinary RISC-V instructions only (`calc-bridge-plain.elf`), default way: 22 conversations, 29 calls, 156,140 positions, 232,415,744 numbers, none different; the next token is that of the code columns at all 144,141 positions where they are not 0. The text
of all 22 of these conversations is the same as with the original calculator, letter by letter; the machine needs 143,596 tokens for it instead of 74,667.

**What this does not show.** One card, 25 questions, always the most probable token. At the start of an answer the chat program's loader writes the stopped program into the layers; the interpreter starts from the same numbers.

Files: `results/chat/` has every conversation with its tokens and findings, `results/chat/TOTALS.txt` the sums (`chat_table.py`), `results/chat_plain/` the same for the plain calculator, `results/chat_small.json` the runs with other small numbers.
