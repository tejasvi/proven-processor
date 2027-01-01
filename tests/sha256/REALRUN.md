# The hash program on the published model

The program of `sha256.s` (136 instruction words, RV32I) hashes a message of at most 55 bytes with SHA-256. Here the published model runs it: no number of the run comes from
another program than the model, except what is loaded at the start.

## What was done

1. The model is the published file (43 layers, bfloat16), run with the public library `transformers` and its own PyTorch kernels, one token at a time, with the library's cache.
2. One token of text goes in first (the closing tag of a tool call). Then the host writes the machine's states into the cache: the 136 words of the program, the 72 constants of the
   standard as read-only data, the message in the first 64 bytes of the memory, padded as the standard says, and the program counter. The 31 registers and 40 words of the working space
   (from address 256 on) hold random numbers, because the theorem asks nothing of them.
3. From then on nothing is fed: every token is the model's own choice, from its start token to its end mark. Two ways to choose:
   *greatest score* over the whole vocabulary of 478,656 tokens; *drawn*: the scores are made into probabilities (softmax in 32 bits, temperature 1) and one token is drawn at random.
4. Two comparisons. All tokens against the records that a separate emulator of the machine writes. The last eight numbers of the text against Python's `hashlib`; the numbers are read from
   the tokens by the rule `numbers` of the proof (pieces of 15 bits, the lowest first).

## Results

Card: NVIDIA L4; torch 2.9.1+cu129, transformers 5.27.1; the setting `allow_bf16_reduced_precision_reduction` of PyTorch is off, as in the original project. All 43 layers and the
whole output head run on every token.

| message | choice of the next token | instructions | tokens behind the start token | equal to the emulator | the last eight numbers | equal to `hashlib` | seconds |
|---|---|---|---|---|---|---|---|
| `abc` (3 bytes) | drawn, seed 2027 | 4,733 | 11,011 | yes, every token | `ba7816bf 8f01cfea 414140de 5dae2223 b00361a3 96177a9c b410ff61 f20015ad` | yes | 1314 |
| the empty message | greatest score | 4,733 | 10,829 | yes, every token | `e3b0c442 98fc1c14 9afbf4c8 996fb924 27ae41e4 649b934c a495991b 7852b855` | yes | 1111 (*) |
| `This message has fifty-five bytes, the most in a block.` (55 bytes) | greatest score | 4,733 | 11,427 | yes, every token | `8cde104e d9927256 ac6a4193 1a912817 2f8929a7 c749787d ab0bf084 5a1c6f5b` | yes | 1111 (*) |

(*) The two messages ran side by side, 11,456 positions in this time.

The instructions are always 4,733, then comes `ebreak`; the tokens end with its fault record and the end mark. The distance between the greatest and the second greatest score was exactly
16,384 at every step from the start token on (the theorem promises 8,192), and the probability of every drawn token was 1 in 32 bits.

How long are such texts? By the emulator, over 120 messages of 0 to 55 bytes: 4,733 instructions each, 10,829 tokens (empty message) to 11,450 tokens (`count_tokens.py`).

## Files

| file | content |
|---|---|
| `sha256.s`, `asm.py` | the program; a small assembler and a test of the words on 58 messages with an interpreter of RV32I |
| `mkrun.py`, `runs/programs.jsonl` | the programs as they were loaded: words, constants, memory, registers, message, expected digest |
| `greedy_run.py`, `sample_run.py` | the two kinds of run |
| `check_run.py` | the two comparisons |
| `runs/greatest_score/NAME.npz`, `runs/drawn/NAME.npz` | `ids`: the numbers of the tokens in the vocabulary, the text token first; `gap`: the distance of the two greatest scores after each token; `probability`: that of each drawn token |
| `mktest.py` | writes a Lean file that compares the specification of the proof with `hashlib` on 60 random messages of 0 to 300 bytes (result: all equal; after turning one bit of each message, none) |

`run_real.py`, `rvhost.py` and `run_common.py` (loading the states, the emulator) are those of the main comparison of circuit and model.
