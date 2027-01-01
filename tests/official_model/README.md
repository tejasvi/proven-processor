# The official RISC-V model: two tests beside the proofs

The closing theorems compare the language model with the official RISC-V model (github.com/riscv/sail-riscv, release 0.14.1), translated into Lean 4 by the released Sail compiler. Two things in this chain are not theorems, and are tested here:
that the translated text behaves as the official model does, and that the host program of the published machine stores the words that the theorems ask for.

**1. Does the Lean text behave like the official emulator?** The emulator is the program that the project itself releases; it is made from the same source through C++, with all extensions in it. Both run the same programs in the same
configuration. Compared after every step: program counter and all registers; at the end: cause, address and value of the exception, and the 32 KB of RAM.

| test | programs | steps | differences | result |
|---|---|---|---|---|
| random programs up to their first exception: all 51 instructions of RV32IM with Zba, and words that are none | 100,000 | 13,268,298 | 0 | `emulator/random_programs.json` |
| programs aimed at the text buffer: loads, stores and jumps at both of its ends and at the end of its page | 30,000 | 3,486,712 | 0 | `emulator/text_buffer.json` |
| one word of every class (three for each opcode, funct3 and funct7; every system word; 16-bit words; ...) | 200,706 | 12,729,663 | 1: `wfi`, which waits; the theorems leave it out | `emulator/single_words.json` |
| control: one bit of one executed word flipped on one side | 10,000 | 1,321,260 | found in 9,076 programs | `emulator/control.json` |
| the same control on programs aimed at the text buffer | 3,000 | 345,593 | found in 2,828 programs | `emulator/text_control.json` |

The programs of the second line made 413,669 loads from the buffer, 9,934 stores into it and 2,993 jumps into it; the stores and the jumps raise the exceptions of the manual in both. A region of 2 KB, as large as the
buffer itself, is refused by the emulator: "does not end on a 4K (page) boundary".

**2. Does the host store the right words?** The published host program decodes every instruction once and stores a packed word. Its function `rom_word` was compared with the Lean definition that stands in the theorems:

| part | cases | differences | result |
|---|---|---|---|
| every one of the 2^32 instruction words, at scattered addresses | 4,294,967,296 | 29,524,992, all in the classes that the theorems leave out (`DECODER.md`) | `decoder/word.json` |
| every branch offset at every address; every jump offset at 256 addresses; every `auipc` constant in every page | 603,979,776 | 0 | the same |

`SPECIFICATION.md` says how the official model was chosen and translated, what one step of it is, and what is left out. `DECODER.md` lists the instruction words on which the machine and the official model differ.

## How to repeat it

First build the proofs (`../../proofs`, `bash check.sh`); the two programs here are compiled against them. Linux, Python 3; no other library.

```
cd emulator; lake build leanrun
curl -LO https://github.com/riscv/sail-riscv/releases/download/0.14.1/sail-riscv-Linux-x86_64.tar.gz      # sha256 de45a89748ca67a8a522b3ac0924c303b5609a16bb50d759bbd08c4d440df0eb
tar -xzf sail-riscv-Linux-x86_64.tar.gz
A="sail-riscv-Linux-x86_64/bin/sail_riscv_sim ../../../proofs/official/rv32im_zba.json .lake/build/bin/leanrun"
python3 difftest.py $A random_programs.json 100000 400 16 11               # programs, instructions, processes, seed
python3 difftest.py $A text_buffer.json 30000 120 16 31 text
python3 difftest.py $A single_words.json 0 4 16 21 words
python3 difftest.py $A control.json 10000 400 16 12 control
python3 difftest.py $A text_control.json 3000 120 16 32 text-control

cd ../decoder; lake build romw
git clone https://github.com/divagr18/qwenputer; git -C qwenputer checkout 0cab57038a8b218dabe481f994174c3437405e3d
python3 compare_word.py .lake/build/bin/romw qwenputer/experimental/riscv word.json 16      # all 2^32 words
```

With 26 processes the five runs against the emulator took about 7 minutes together; with 30 processes the comparison of all words took 11 minutes.
