# Seventh check: attack on the theorems about the chat and about the program that adds

Files: the frozen folder with the list of checksums 02ea0142... (436 Lean files). Theorems: `chat_serves_riscv`, `chat_serves_faultless`, `calculator_serves_riscv`, `calculator_call_serves`, `calculator_call_exists`, `sum_serves`, `sum_total`, `sum_chat`,
`sum_once`, `reply_right`, `reply_two`. I attacked three states of it: a snapshot of 06:20 UTC, the folder with the list 4122da9c..., which had the fourth mistake below, and this one; the last table says what was done on which. Programs in `code/chat/`,
results in `data/chat/`.

## Verdict: PASS for the theorems; the words around them needed three repairs
Each theorem says what its comment says. Real conversations meet every condition and fit at every position, planted errors are refused. Four forms before this one did not pass; each was repaired. I found the first three; the fourth was found by another reader after I had passed it.
1. **No progress was asked.** A machine that writes tokens without end while the official model stands still met the first form, and so did tokens of the machine between two words of the language model. Now every token is accounted for.
2. **Empty theorem.** `FaultTok` took the number of a fault from all natural numbers, so the start token of every run was a "fault", and `chat_serves_faultless` and `calculator_serves_riscv` said nothing about any chat with a tool call. Now it names the
   eight tokens 478212 to 478219 and no others (proven: `Fault2.lean`).
3. **Too much room.** The bound on the tokens counted from the closed call, so 20,000 idle tokens at the end of a run were allowed. Now it counts from the last token of the text, and they are refused.
4. **The own numbers of a word.** The two norms of a layer run over all 3,968 columns. At a token of the text its own numbers stand in the 2,560 original columns; the definition had zeros there, which is right at tokens of the processor only. I had read it
   without asking, and my check of single operations had covered tokens of the processor only. Now the definition has these numbers, any of size up to 2^16. In the published file they are at most 0.193, the sum of their squares at most 1.2 beside 62 times 2^80; with
   rounding to the nearest number they change nothing, but a library that cuts off or rounds up could give another last bit.

**What the words have to say** (a first form of the paper did not; it was corrected):
- **A fault is not visible.** The chat program shows only tokens of the text; the report of a fault consists of tokens of the processor. In 23 runs that end with every kind of fault the user reads one new line, the same as at a normal end. (Faults that RISC-V asks for
  are covered by `chat_serves_riscv`; the condition is there because of two places where only the processor reports one.)
- **The sentence of the language model behind an answer is its own.** In one recorded chat the program answered `error` to `1000 - 1`, and the language model then wrote 999. "Never a wrong number" is true of the answer of the program only.
- **The 32 original layers** are left out at tokens of the processor, not wherever the code columns name a token: at `</tool_call>` and at every printed character the chat program computes them and does not use the result.

## Real conversations in the statement (`RunChat.lean`, `conversations.txt`)
The author's chat program, unchanged, on an L4, with the author's calculator in plain instructions and with the program that adds. Every token was kept; then the official model was executed along them with the definitions of the statement.

| what | calls | tokens | instructions of the official model | result |
|---|---|---|---|---|
| twelve conversations; the longest calls have 108, 119, 180 and 196 tokens | 31 | 126,417 | 104,122 | fit at every position: 529 printed characters, 31 new lines |
| thirty odd programs on the eleven published layers with the author's loader: all 260 characters, 23 ways to end a run, empty, nested and twice closed calls, calls of 79 and 80 tokens, runs of 55 to 70 instructions, random programs | 136 | 12,389 | 7,793 | 29 fit; the 30th reaches the last word of the code memory and is refused by the condition on it, as it should be |
| calls of 79 to 400 tokens on the eleven published layers, with a program that prints what stands in the rows 1, 2, 79 and 80 of the buffer, and with the program that adds | 63 | 59,559 | 41,708 | fit at every position |
| planted errors in the twelve conversations: wrong, missing, doubled characters, no new line, another sign for it, no run, a run cut short, answers exchanged, another digit in the call, idle tokens | | | | 414 of 422 refused; 5 of the others change a call to which the answer is `error` both times, 3 put 20,000 idle tokens before a first character that needs more than 1,500 instructions |

- **Conditions.** All 65,536 words allowed, last word empty, no fault token, first word no closing tag. The 2,734 words of `Calc.program` are those of the firmware file, the 107 of `Adder.program` too.
- **Loader** (`load_author.py`, `loader.txt`). `core.snapshot` and `hf.inject` of the author, unchanged, write a parked program into states that held noise before: 3,211,264 entries in 103 heads, all as `ChatStarts` allows them, for both programs. `loader.txt` compares with one example of such states, `loadS`, and prints `different 252`: the two constants in the rows 2 to 127 of the counter of instructions, 2^24 in the example and 0 from the loader.
  Nothing is asked of these rows: `Written.cnt1` speaks of row 1 only, `KeptC` of rows 0 and 1. The rows of zero words that it counts are left empty by the loader, which `Written` allows too.
- **Sums** (`SumText.lean`, `sum_text.txt`). In the five conversations with the program that adds, the words of the language model alone give the whole text with `sumText`, and `replyTo` stands behind each of the 11 calls of at most 80 tokens. Behind the one of 180
  tokens it does not: the program printed `error` for a plain sum. Calls of exactly 79, 80 and 81 tokens were answered rightly. But a call of 195 tokens, whose last token is `<`, got a wrong number: 144 for a sum of 182.
- **The call of `calculator_call_exists` and `calculator_call_serves`.** The author's chat program, asked for 17 + 25, wrote exactly the text of these theorems, 44 tokens, and the official model takes 2,606 instructions for it, as the comment says. Registers,
  memory and program counter at the start are those of the author's parked calculator.
- **How long an answer takes.** In the recorded calls of the program that adds, the tokens of the processor were at most 23 percent of the bound in `sum_serves`, 3,100 and 126 for each character of the call.
- **Characters** (`text_bytes.py`, `text_bytes.txt`). The stored row of a text token holds the first 16 bytes of its spelling for 248,070 tokens; the 250 reserved tokens 248070 to 248319 have an empty row. 6,881 tokens are longer; of those that could stand in a
  sum only blanks and plus signs are cut off. For each of the 260 characters that a program can print, the tokenizer spells `charTok p` as this character.
- **Every operation, at tokens of the processor and at words.** At the tokens named here each operator was computed again exactly from its real inputs. Tokens of the processor: 272 in the compact way of the chat program on the L4, 5.0 billion results, and 60 behind a call of
  200 tokens, 1.1 billion, all 0 wrong (`lines32_chat.py`). Words, tags, printed characters and new lines of recorded chats (`words32.py`): eight whole chats, 860 tokens of the text (629 words, 13 closing tags, 218 printed characters and new lines), in the compact way on the L4 and in both ways on an EPYC, two of them with the library's own modules on the L4 too; and the calls of 108 to 196 tokens of four more chats in both ways on both machines, 614 tokens of the text. In all 122.9 billion results, 50.0 on the L4 and 72.9 on the EPYC, 0 wrong (`totals.txt`). In each norm the original columns were the stored row, and no layer changed them; the mean was 2^74 every time.
- **Very small factors.** From token 90 to token 96 of a call the small counter stands between 2^-127 and 2^-133 in front of the units of the second layer, then it is 0. One row there multiplies it with 2^30. The L4 gives this product; the 16-bit dot products of the
  EPYC read the factor as 0 (`tiny_rows.py`). The definition allows both: the norm's line lets a result below 2^-126 be 0, and with this 0 every row of the part fits (28 tokens in four chats). My first count had called these rows wrong; the repaired one knows both.
- **The compact copy, line by line** (`compact_check.py`). On a card the chat program runs the eleven layers with every matrix cut down to the block of its stored numbers and without the heads that have no output. Put back into the full size the blocks give the
  published matrices: 1,631,006,720 numbers, 184,856,284 of them in the blocks, 0 different; no block that reads the stream begins before column 2560; the heads left out have no number in the output matrix. The copy keeps as many key heads and units in each layer as the definition has
  (`hd l`, `ff l`: 103 key heads and 45,070 units in all). In each pass through a layer the same 86 operators run in the same order, 19 of them only copy, count, change a sign or widen a number, and each of the other 67 was held against its line; added are slices, and zeros
  that are put back for rows that were cut off. 15 of the 88 products of a token have an empty block; these are the rows without stored numbers.

## Definitions, build, kernels
| what | on which state | result |
|---|---|---|
| 48 planted errors in the definitions: the chat program, what is kept of a call, the beginning, each rule of `OfficialChat`, the pace, the conditions, the sum, one word of the program (`planted_definitions.txt`) | snapshot | all stop the build, the unchanged control builds |
| 8 more in the repaired lines: no bound for the own numbers, a bound of 2^40, zeros again, either norm over 1,408 columns, the columns exchanged, own numbers at tokens of the processor, the row of another token | 02ea0142 | all stop the build, the unchanged control builds (103 files) |
| build with my own script, 432 files from nothing, then the changed ones on top of it | all | 436 of 436 files, no error |
| the 69 chats of the table above in the statement | 4122da9c, 02ea0142 | the same result |
| axioms by my own walk over the export, 61 theorems | 02ea0142 | propext, Classical.choice, Quot.sound, nothing else |
| nanoda from an empty environment | 4122da9c: 42,763 declarations; 02ea0142: 42,892 | accepts (rc 0, 832 s, 98 GB); accepts (rc 0, 774 s, 96 GB) |
| Lean's own kernel from an empty environment, the same files | as above | accepts (rc 0, 4,453 s, 28 GB); accepts (rc 0, 4,097 s, 28 GB) |

## What these theorems do not say
- One answer only: with the next question the chat program begins with the loaded state again.
- Not whether the language model calls the program, copies the question correctly, or repeats the answer correctly.
- Not that the calculator is right, apart from the one call 17 + 25; and nothing about the published calculator, which uses instructions of the processor's own.
- Of a call with more than 80 tokens the program sees the first 79 and the last. The program that adds then answers to a text with a hole.
- Not that the answer comes: the chat program stops after 60,000 tokens of the processor, or at its limit for the text; for a call of at most 450 characters the theorem gives a bound below that, for longer ones not.
- An answer whose first word is the closing tag, the option with a separate executor in the chat program, and a printed number from 260 to 511, at which the chat program stops with an error.
- That the loader always writes what `ChatStarts` asks for is tested, not proven. The assumptions on the library are those of the first theorem.
