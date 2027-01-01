# Tool calls longer than the text buffer

The layers copy the text of an open tool call into a buffer that a program can read: row i gets the first 16 bytes of the i-th token. The buffer has 80 rows, and the theorem asks
that the call in front of a run has at most 80 tokens. This page tests what the published model does with longer calls. It is a test, not a proof.

**Result.** Nothing goes wrong up to 400 tokens, the longest call tried. Every token of every run is the one that our emulator gives, and every number behind the 11 layers is the exact one.
What is lost is text: from the 80th token on all tokens go into row 80, one over the other, so a program sees the first 79 tokens and the last one.

| text tokens in the open call | programs | positions | machine tokens | other than the emulator's | numbers compared | different |
|---|---|---|---|---|---|---|
| 79 to 80 (2 lengths) | 4 | 2,458 | 2,068 | 0 programs | 38,069,504 | 0 |
| 81 to 119 (11 lengths) | 22 | 16,514 | 13,948 | 0 programs | 255,768,832 | 0 |
| 120 to 126 (3 lengths) | 6 | 3,988 | 3,138 | 0 programs | 61,766,144 | 0 |
| 127 to 156 (11 lengths) | 22 | 17,538 | 14,020 | 0 programs | 271,628,544 | 0 |
| 157 to 400 (7 lengths) | 14 | 13,685 | 9,791 | 0 programs | 211,953,280 | 0 |

In all 68 conversations, two at each of 34 lengths: 54,183 positions, 839,186,304 numbers.
"Compared" are the 1,408 machine columns behind each of the 11 layers at every position, text included, with the exact interpreter (`../circuit`).

## What was run

- *The conversation.* A user's turn and the beginning of the answer; the host writes program, memory and registers; then the opening tag, 79 to 400 tokens of text, and the closing tag. From there on the
  model goes alone, one token at a time, always the token with the greatest score in the whole vocabulary: the start token, the records of the program, the end. 35 of the conversations ran through all 43
  layers. The other 33, all with the checksum program, ran through the eleven layers of the processor, the last norm and the output head.
- *The text.* Long expressions for the calculator, English sentences in JSON, program text, text in other scripts with symbols, and random tokens.
- *The programs.* At each length two: a random program that mostly loads from the buffer and around it, and a program that computes a checksum over the buffer and prints it (every fifth word of the 80 rows;
  at 81, 127 and 400 tokens all 320 words).
- *The machine.* `Qwen3_5ForCausalLM` of transformers 5.27.1, unchanged, bfloat16, torch 2.9.1, NVIDIA L4. With all layers about 10 positions a second, with eleven about 30.

## Why nothing changes

The layers do not count the tokens in whole numbers. They keep 128 * 2^-k in the recurrent state and halve it at every token of the call. The second layer reads it, makes 80 marks "more than m
tokens" from it (m = 0 to 79), and takes it out of the stream again. The marks choose the row. Measured inside that layer, token by token up to 400 (`results/longcalls/counter_gpu.tsv`
on the graphics card; `counter_cpu.tsv` on a processor, 200 tokens, the same):

| after k tokens | the number in the state (32 bits) | the number that the head hands over (16 bits) | marks that are on |
|---|---|---|---|
| 1 to 79 | 128 * 2^-k | 2^-k | k |
| 80 to 119 | 128 * 2^-k | 2^-k | 80 |
| 120 to 156 | 128 * 2^-k, below the normal numbers from k = 134 on | 0 | 80 |
| from 157 on | 0 | 0 | 80 |

- *16 bits.* These numbers have the same range as 32-bit ones, down to 2^-126, and with fewer digits down to 2^-133. So nothing happens near k = 89; that number belongs to the weights that
  compare the counter (8 * 2^m, for m up to 79). The head's norm stores 2^(-14-k) in 16 bits. At k = 120 this is 2^-134, half of the smallest number there is, and it is rounded to 0.
- *32 bits.* The state itself reaches 0 at k = 157, where it would be 2^-150.
- *Zero is no error here.* A mark is on when 2^-k is small enough against 2^-m. For 0 every mark is on, which says "at least 80 tokens", and that is right. The same holds for every longer call, so
  there is no length at which this counter fails.
- *The exact interpreter* accepts the counter up to 126 tokens. From the 127th on it was held at 2^-126 for the comparison; the columns behind the layers do not depend on it.

## Repeat it

    python code/longcalls.py make PROGRAMS.jsonl MODEL/tokenizer.json ../runs
    python ../runs/run_real.py MODEL PROGRAMS.jsonl RUN --full          # or --by-head: the eleven layers, the last norm and the output head
    python code/longcalls.py compare PROGRAMS.jsonl COMPARED.json MODEL ../circuit ../circuit/data/circuit.npz ../runs RUN;  python code/longcalls.py table COMPARED.json
    python code/longcalls.py counter COUNTER.tsv MODEL ../runs cuda 400

Results: `results/longcalls/`. The exact circuit alone, without the model, writes the right tokens for all 68 programs of the list (34 lengths, two programs each).
