# proven-processor

A machine-checked proof that the computer inside a language model calculates right.

[Qwenputer](https://github.com/divagr18/qwenputer), by Divyansh Agrawal, is the language model Qwen3.5-4B with eleven more layers in front of it. A compiler computed their weights, and together they are a 32-bit RISC-V processor. To calculate something, the language model writes a call, the processor runs a program on it, token by token inside the same model, and the result appears in the chat.

Its author tested the processor on millions of instructions. This repository has a proof in Lean 4 that it is right.

![A recorded chat: the language model writes a call for 17 + 25, and the processor in its weights prints 42](docs/chat.png)

1. The processor takes exactly the steps that the official RISC-V specification asks for, for every program of the standard integer instructions (RV32IM with Zba), any memory and any number of steps.
2. The chat shows exactly what such a program prints, whatever the language model writes around it.
3. With the small adding program from `proofs/adder_program/` in the processor, every complete answer to a call of at most 80 tokens is the right sum, or the word `error` if the call holds no sum.

The proof is about the published file with its 16-bit numbers, rounding included. It leaves out a few instructions and two cases at the edges of the memory. The calculator that ships with Qwenputer uses six instructions of its own and is not covered. Compiled without them, it is covered. Nothing is proven about the words of the language model. In one recorded chat it repeated a right 28-digit sum but left out three digits.

One assumption matters in practice: PyTorch has to add in 32 bits. On ARM Neoverse-V2 with PyTorch 2.9.1 it does not, and there the same model answers 226 for 15 x 15.

Paper: [The computer inside a language model, proven correct](https://doi.org/10.5281/zenodo.25851644). All test results: [data record](https://doi.org/10.5281/zenodo.25851640).

## Try it

### Does your machine calculate as the proof assumes?

    cd tests/machine
    python3 check_machine.py

This takes about a minute and needs PyTorch and numpy, no model. It takes the graphics card if there is one, and the answer holds for the version and settings of PyTorch that you have. The last line says `NO VIOLATION OF TABLE 1 FOUND` or `VIOLATION OF TABLE 1` with the line of that table in the paper. No such test can try every sum.

### Ask the model for a sum

The model is a download of 19 GB and needs about 20 GB of memory, on a graphics card or without one. From the top folder of this repository:

    git clone https://github.com/divagr18/qwenputer
    git -C qwenputer checkout 0cab57038a8b218dabe481f994174c3437405e3d
    python3 -m venv env
    env/bin/pip install torch==2.9.1 transformers==5.27.1 numpy
    bash tests/fetch_model.sh ~/qwenputer-model
    PYTHONPATH=qwenputer/experimental/riscv env/bin/python -m chipformer.rv.chat ~/qwenputer-model --firmware proofs/adder_program/sum.elf --ask "Use calc: what is 1234567890123456789 + 9876543210987654321?"

This is Agrawal's chat program with the adding program in the processor. It shows the call, the processor's answer between `<tool_response>` and `</tool_response>`, here `11111111101111111110`, and what the language model makes of it. The answer took 28 seconds on an NVIDIA L4. Without a graphics card it takes some minutes.

With `--firmware tests/calculator/out/calc-bridge-plain.elf` the calculator without the added instructions runs instead.

### Check the proof

    cd proofs
    bash check.sh 8

You need Linux, git, Python 3 and [elan](https://github.com/leanprover/elan). The command fetches Lean's library Mathlib, builds everything and gives the finished theorems to two proof checkers that were written independently. `ALL OK` means that both accepted them and that they rest on the three standard axioms of Mathlib alone. This takes about an hour and a half on a server with 128 GB of memory. `SMALL=1 bash check.sh 1` needs 48 GB and leaves out the run of these two checkers at the end.

`proofs/READING_ORDER.md` leads through the theorems and the definitions under them.

## Before you rely on it

- The theorems speak about one token at a time. On ARM Neoverse-V2, PyTorch 2.6 to 2.11 round partial sums to 16 bits; 2.12 and 2.13 do so when several tokens are computed in one pass; from 2.14.0 on the sums were right.
- On NVIDIA cards set `torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False`, as Agrawal's software does. With PyTorch's default, sums went wrong as soon as several tokens were computed in one pass, from 2 on an A100 and from 64 on an L4.
- flash-linear-attention 0.6.2 makes the processor go wrong when it reads many tokens at once. Release 0.5.2 and the code of the transformers library are right.
- When tokens are drawn at random on a CPU, PyTorch 2.9.1 can draw a token that has probability 0, about once in 20 billion tokens.
- A program that runs past the last word of the code memory goes on at the first word, where the standard asks for a fault.
- The theorems are about the layer code of transformers 5.27.1, with the file loaded in its own 16-bit format.
- The chat program ends an answer after 60,000 tokens of the processor, and after 600 tokens of text if `--max-new` does not say more. A number can be cut off there.
- A call of more than 80 tokens loses the tokens between the 79th and the last one, and the answer can then be wrong without a warning.

## The folders

| folder | content |
|---|---|
| `proofs/` | the whole proof as one Lean project: the stored numbers of the eleven layers, the official RISC-V model in Lean, the theorems, the adding program |
| `tests/` | the programs of the tests: the check of your machine, the comparison with the running model and with whole chats, the calculator without the added instructions, the search for errors over all values |

The programs and Lean files are under Apache-2.0. The stored numbers come from the model file (Apache-2.0), parts of the format from the code of Qwenputer (MIT), and the official RISC-V model is under BSD-2-Clause. See `LICENSES.md`.
