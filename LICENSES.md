# Licences

| part | licence |
|---|---|
| all programs and the Lean sources written for the paper | Apache License 2.0, full text in `LICENSE-Apache-2.0.txt` |
| texts, tables, results, programs in machine code that the tests ran | Creative Commons Attribution 4.0 International (CC BY 4.0), full text in `LICENSE-CC-BY-4.0.txt` |

Parts of others keep their own terms:

| part | source | licence |
|---|---|---|
| the numbers in `proofs/src/Chip/Data/`, `tests/circuit/data/`, `tests/search/named/` and `tests/data_to_lean/` | the eleven added layers of the model file Qwen3.5-4B-Qwenputer by Divyansh Agrawal (https://huggingface.co/divagr1925/Qwen3.5-4B-Qwenputer) | Apache License 2.0 |
| names of units, heads and columns in the same folders; the word format of the program memory, which the Lean files restate | the code of Qwenputer (https://github.com/divagr18/qwenputer) | MIT |
| `tests/calculator/out/` and `proofs/src/Calc/Program.lean`, the calculator of the chat in machine code | compiled from the author's sources `calc.c`, `crt0.S` and `sys.c` in the code of Qwenputer, with our header `bn.h` (Apache License 2.0) in place of the author's | MIT |
| four small functions in the same machine code: `memcpy`, `memset`, `exit`, `__libc_fini_array` | picolibc 1.8.6 (https://github.com/picolibc/picolibc) | the FreeBSD licence (`memcpy`, `memset`), BSD 3-Clause (`exit`), a short permissive licence (`__libc_fini_array`) |
| `proofs/official/` | the RISC-V Sail model, release 0.14.1 (https://github.com/riscv/sail-riscv), translated into Lean by its own compiler; the text of the translation is not changed | BSD 2-Clause |
| a small library that the translation needs, fetched by `check.sh` | lean-sail (https://github.com/rems-project/lean-sail) | not included |

`LICENSES-third-party.txt` holds these licence texts with their copyright lines. The model file itself is not included; `tests/fetch_model.sh` fetches it from its author's page and compares its checksums.
