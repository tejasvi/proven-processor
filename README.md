# proven-processor

This folder goes with the paper "The computer inside a language model, proven correct" (https://doi.org/10.5281/zenodo.25851644).

The public language model Qwenputer, by Divyansh Agrawal, carries a processor in its weights: eleven computed layers in front of Qwen3.5-4B. It runs programs for RISC-V, an open processor standard, and the user reads the result in the chat. The Lean project here proves when one can rely on it:

1. **The processor.** For every program made of the base instructions, multiplication, division and shifted additions (RV32IM with Zba), any memory and any number of steps, the tokens that the language model chooses are exactly the steps that the official RISC-V specification asks for, faults included.
2. **The chat.** In the author's chat program, with any program of these instructions and whatever the language model writes (only the first word of an answer must not close a call), the user reads at the end of every tool call exactly what the program prints when the official RISC-V model runs it on what the processor keeps of the call, the first 16 bytes of each of up to 80 tokens.
3. **A sum.** With a small program of ours that adds numbers (`proofs/adder_program/`), the answer itself is proven: every complete answer to a tool call of at most 80 tokens is the sum, if the call holds whole numbers with plus signs between them, and otherwise the word `error`.

Left out are a few special instruction words and two cases at the edges of the memory, and in the first theorem the system call that prints a character; the paper lists them.

The theorems are about the published numbers and the published code, with 16-bit numbers and rounding. They hold on every machine that does what Table 1 of the paper says: PyTorch works in 32 bits inside each operation of this code, with the file loaded in its own 16-bit format, rounds single operations as the standard IEEE 754 asks and adds products in any order, and the few functions of the code have the values listed there.

| folder | content |
|---|---|
| `proofs/` | the whole proof, one Lean 4 project: the stored numbers of the eleven layers as data, the official RISC-V model in Lean, what is assumed of a library (`src/Chip/Lib*.lean`), the theorems (`src/LibRiscv.lean`, `src/ChatServes.lean`, `src/ChatCalc.lean`, `src/ChatSum.lean`), the program that adds (`adder_program/`) |
| `tests/` | the programs of the tests: a check of your own machine, tests of chips and libraries, exact interpreter, comparison with the running model and with whole chats, the calculator without the added instructions, search for errors over all values, the separate checker. The results are in the data record (https://doi.org/10.5281/zenodo.25851640) |

## Check the proof

    cd proofs
    bash check.sh 8

It needs Linux, git, Python 3 and [elan](https://github.com/leanprover/elan), no GPU. It fetches Lean's library Mathlib, builds everything and gives the finished theorems to two kernels, the programs that check every step of a proof, which were written independently. `ALL OK` means that both accepted them and that they rest on nothing but the three standard axioms of Mathlib. This takes about an hour and a half on a server with 128 GB of memory. `SMALL=1 bash check.sh 1` leaves out the second check by the two kernels and builds one file at a time, which needs 48 GB and takes about an hour and forty minutes. `proofs/README.md` gives time and memory, and `proofs/READING_ORDER.md` leads through the main definitions that stand under the theorems.

## Test your own machine

    cd tests/machine
    python3 check_machine.py

It tests seven of the nine lines of Table 1 on your machine and explains the other two. The last line says `NO VIOLATION OF TABLE 1 FOUND`, or `VIOLATION OF TABLE 1` with the line of the table. No such test can try every sum. It takes the graphics card if there is one, else the main processor, with the version and settings of PyTorch that you have, and the answer holds for this combination only. It needs PyTorch and numpy, and no model file, and takes about a minute. On ARM Neoverse-V2 with PyTorch 2.9.1 it ends with `VIOLATION OF TABLE 1: sum of products`.

## Ask the model for a sum

From this folder:

    git clone https://github.com/divagr18/qwenputer
    git -C qwenputer checkout 0cab57038a8b218dabe481f994174c3437405e3d
    python3 -m venv env
    env/bin/pip install torch==2.9.1 transformers==5.27.1 numpy
    bash tests/fetch_model.sh ~/qwenputer-model
    PYTHONPATH=qwenputer/experimental/riscv env/bin/python -m chipformer.rv.chat ~/qwenputer-model --firmware proofs/adder_program/sum.elf --ask "Use calc: what is 1234567890123456789 + 9876543210987654321?"

This is the author's chat program, with the program of Theorem 3 in the processor. At the end it shows the call that the language model writes, the answer of the processor between `<tool_response>` and `</tool_response>`, here `11111111101111111110`, and what the language model makes of it. `lock error None` in the last line means that an emulator, which the author's program runs beside the model, agreed with every token. We saw 28 seconds for this answer on an NVIDIA L4, with 18.2 GB of its memory in use. The same command also runs without a graphics card: 5 minutes for `17 + 25` on eight threads of an Intel processor, with about 20 GB of memory. A warning that flash-linear-attention is not installed is as it should be, because the theorems are about the library's own code. With `--firmware tests/calculator/out/calc-bridge-plain.elf` the calculator without the added instructions runs instead.

## What to know before you rely on it

- The theorem speaks about one token at a time, on a machine that does what Table 1 says. On ARM Neoverse-V2 with PyTorch 2.6 to 2.11 partial sums are stored in 16 bits, and with 2.9.1 the model computes 15 x 15 = 226 there. PyTorch 2.14.0 to 2.16.0 were right in our tests, and so were 2.9.1 and 2.11 to 2.13 with oneDNN switched off. PyTorch 2.12 and 2.13 as they come are right for one token at a time only.
- On NVIDIA cards set `torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False`, as the author's software does. With PyTorch's default the sums were wrong on the A100 from 2 and on the L4 from 64 tokens or programs in one pass on; one token at a time they were right with both settings.
- Read a prompt that contains finished runs with the transformers library's own code, or with flash-linear-attention 0.5.2, the release that the author used; the routine of 0.6.2 that reads many tokens at once makes the processor go wrong.
- When tokens are drawn at random on a CPU, PyTorch 2.9.1 can draw a token with probability 0, about once in 20 billion tokens (its random number is then exactly 0). On graphics cards, and when the token with the greatest score is taken, this does not happen.
- A program that runs past the last word of the code memory goes on at the first word, where the standard asks for a fault.
- The published calculator uses six instructions for long numbers that the author added to the standard; the theorems do not cover them. `tests/calculator/` has the same calculator without them; the chat program takes it with `--firmware`.
- The theorems are about the layer code of transformers 5.27.1 with the file loaded in its own 16-bit format. The test command does not notice another version of the code or another format.
- The chat program ends an answer after 60,000 tokens of the processor, over all its calls, and after 600 tokens of text, if `--max-new` does not say more; a number can be cut off there.
- The theorems say nothing about the words of the language model. It has to call the processor when it should, to copy the question correctly, and to repeat the answer as it is; in one of our chats it did not.
- The model file itself is not here; `tests/fetch_model.sh` fetches it from its author's page.

Licences: Apache-2.0 for the programs and Lean files written for the paper; the stored numbers come from the model file (Apache-2.0), parts of the format from the code of Qwenputer (MIT), and the official RISC-V model is BSD-2-Clause. See `LICENSES.md`.
