# The instruction words on which the machine and the official model differ

The program memory of the machine holds words that its host program has decoded before (`rom_word` and `decode` in `chipformer/rv/ref.py` of github.com/divagr18/qwenputer, commit 0cab5703; sha256 of the file
b06a3e07313ed409a8bab66e0cbb75f5e9dd99acda0f1b8dc147355400ba9638). For which of the 2^32 instruction words does the host store something else than the official RISC-V model asks for?

For 4,265,442,302 words the two agree in kind, registers, immediate, jump target and in what is illegal. The other 29,524,994 fall into these classes, and the theorems leave them out, together with the one word `ecall`, which
they treat separately:

| class | words | example | official model, 32 bit, M and Zba | machine |
|---|---|---|---|---|
| opcode 0x0F, funct3 = 2 to 7: cache instructions (2) and reserved words (3 to 7) | 25,165,824 | 0x0000200F | illegal instruction | does nothing, goes on |
| opcode 0x2B, funct3 = 0: the machine's own instruction | 4,194,304 | 0x0000002B | illegal instruction | prints a digit |
| opcode 0x0B, funct7 = 0, funct3 = 0 to 4: the machine's own instructions | 163,840 | 0x0000000B | illegal instruction | long-number instructions |
| opcode 0x73, funct3 = 2, 3, 6, 7 with source 0: reads of `cycle`, `time`, `instret`, their upper halves, `mhartid` | 896 | 0xC0002073 | illegal instruction | rd = 0 |
| the same reads of `misa` | 128 | 0x30102073 | illegal instruction | rd = 0x40001100 |
| `mret`, `wfi` | 2 | 0x30200073, 0x10500073 | legal in machine mode | illegal instruction |

Different in name only: `sret` (the official model decodes it and then refuses it, because there is no supervisor mode; the machine: illegal) and `fence.tso` (a fence in both).

**How it is known.** (1) Proven in Lean: for every 32-bit word the official decoder gives what the plain decoder `Step32.decode` says (`../../proofs/src/Link/Decode.lean`, `decode_official`). (2) Proven in Lean: the word that the closing
theorems ask the host to store is `RomWord.romWord address (Step32.decode word)` (`../../proofs/src/SameWord.lean`, `same_word`; `../../proofs/src/RomWord.lean`, 75 lines, can be read alone). (3) Computed, no samples: the author's
function `rom_word`, the original file, against `RomWord.romWord` as a compiled program, for all 2^32 words and for all offsets that depend on the address (`decoder/compare_word.py`, result `decoder/word.json`). `mret` and `wfi` do not show
there: both sides store 0, "illegal"; it is the official model that would execute them.

**`fence.i`** (opcode 0x0F, funct3 = 1, 4,194,304 words) is inside the theorems. The official decoder has no condition on the extension Zifencei at this place: the full model accepts these words in every configuration and does nothing in a
sequential run. The machine does nothing either, and since nothing can write into the code memory this is also what the instruction means here. (Whoever translates the official model with a list of modules must keep the module Zifencei, or these
words will look illegal.)

**What this means for a program**
- Opcode 0x0F with funct3 = 0 or 1 is right for all settings of the other fields; the official text says "base implementations shall ignore these fields".
- A program that contains a word of these classes but never executes it is not affected.
- If a program executes one of the first five classes, the official model raises an illegal-instruction exception, its program counter leaves the code memory, and the run is no longer a run of the theorems. Nothing is claimed about what the
  machine does there.
- With the extension Zicsr switched on the official model would accept the reads of counters. `mhartid` = 0 and `misa` = 0x40001100 (32 bit, I and M) are then the official values for such a processor; `cycle`, `time` and `instret` count in the
  official model and read 0 in the machine.
