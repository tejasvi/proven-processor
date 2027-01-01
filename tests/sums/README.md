# A program that adds, in the author's chat

`sum.elf` is a program of 107 instruction words for the published chat (`chat.py --firmware sum.elf`). It reads the text of a tool call. If that is a plain sum, numbers with plus signs between them, it writes the sum; for every other text it writes `error`. These are the tests before the proof.

| test | calls | result |
|---|---|---|
| `on_reference.py`, the author's reference machine without the language model: the sums as the model should write them, with and without blanks, and texts that are no plain sums | 55 | all right; `1000 - 1`, `25 * 4 + 30`, `1.5 + 2.25`, `-5 + 12`, numbers with commas and a text that is too long give `error` |
| `random_calls.py`, random sums, spoilt sums, spoilt frames, texts of up to about 200 tokens, any tokens, against the rule written down a second time; each from a fresh start and all as one conversation | 23,000 | 0 not as the rule says, at most 8,866 tokens of the processor in a call (`results/random_calls.txt`); 300 of them once more on the author's reference machine, the same text |
| `chat_sums.py`, twenty questions in the author's chat program, unchanged, on an NVIDIA L4 (PyTorch 2.9.1, greatest score) | 24 | see below |
| the command of the README of this data set, in a new folder with freshly installed packages | 2 | on an NVIDIA L4, 59 seconds in all (`results/asked_on_an_l4.txt`); `17 + 25` without a graphics card, 310 seconds (`results/asked_without_a_card.txt`) |

**In the chat.** The language model wrote 24 calls for the twenty questions, one to three in an answer, with up to 15 numbers, up to 39 digits, and up to the full 80 tokens. Every token of the processor was the one that the reference machine expects, every answer was the sum of the numbers in its call, and the calls held the numbers of the question. An answer took 1,171 to 4,728 tokens of the processor and 8 to 32 seconds.

**What the language model makes of an answer is another matter.** In question 3 the processor wrote 9999999999999999999999999999, with 28 digits, which is right. The sentence of the language model behind it repeats the number with 25 digits.

**What `error` is good for** (`results/sum_chat_other.json`). Asked for the sum of twenty numbers, the model first wrote a call of 120 tokens, more than the buffer holds. It read `error`, made two calls with ten numbers each and a third with the two results, and gave the right sum, 9030. A first draft of the program had no check: on the same call it wrote 4191, without a word. After `1000 - 1`, `25 * 4 + 30` and `-5 + 12` the model read `error` and gave the value by itself; for `1.5 + 2.25` it tried four more calls and had given no value when our limit of 600 text tokens ended the answer.

    python3 on_reference.py AUTHOR MODEL/tokenizer.json sum.elf
    python3 random_calls.py AUTHOR MODEL/tokenizer.json EMU sum.elf 20000 1
    python3 chat_sums.py AUTHOR MODEL sum.elf OUT.json [other]

AUTHOR is the folder `experimental/riscv` of github.com/divagr18/qwenputer, EMU the emulator of the plain calculator's tests (`emu.c`).
