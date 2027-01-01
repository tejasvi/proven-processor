# The separate check

A second AI agent, which had no part in the proof, was asked to break it. It wrote its own reader of the model file, its own RISC-V emulator and its own evaluator of the layers, and it read every definition under the
statements. These are its reports as they were written, with names of machines and folders taken out, its programs and its results.

| report | question | answer |
|---|---|---|
| `reports/1_ten_instructions.md` | Do ten theorems about the weights say what they seem to say? | yes, with two restrictions |
| `reports/2_run_theorem.md` | Are the definitions of the machine, the loaded states and the run those of the model? | the first version failed, the present one passes |
| `reports/3_exact_theorem.md` | The theorem against the official RISC-V model in exact arithmetic | passes; three objections to the first version, all repaired; a build from mixed files was found and thrown away |
| `reports/4_circuit_and_search.md` | Do the comparison with the exact circuit and the search over all values meet their bars? | yes |
| `reports/5_later_calls_and_exit.md` | Later calls in one conversation, and the exit call | pass, with limits |
| `reports/6_rounding_and_sha256.md` | The theorem about the running model, with every number rounded; the theorem about SHA-256 | pass; one statement said more than was proven and was repaired |
| `reports/7_library_statement.md` | The statement that the paper prints: the model as a library computes it, operation by operation in 32 bits | pass; three things have to be named beside the table of assumptions |
| `reports/8_chat.md` | The chat: what the user reads, the calculator, and the program that adds | pass; four forms before this one did not: one of them was empty, and one mistake was found by another reader; three sentences of the paper were corrected |

Reports 1 to 6 were written while the proof grew. Report 7 was written on an earlier state of the proof, without the chat. Its theorems are unchanged; the lines of a layer got one more argument since, the numbers in the 2,560 original columns, which are 0 in these theorems. Report 8 is on what is new, the chat.
The lists of checksums that the reports belong to: report 8 to 02ea0142..., the Lean files of this publication as they were frozen; report 7 to fde7f638... and 0c55d303...; report 6 to ffc00b14...; report 3 to the list
`data/theorem/final_sources.sha256`; reports 2 and 5 name their files by the first digits of their checksums; report 1 is on the 83 files that there were at that time, and report 4 on programs and data, not on Lean files. Each report has sentences that the paper must not say.

**Programs.** `code/ten`, `code/run`, `code/theorem`, `code/operations` and `code/chat` belong to reports 1, 2, 3 to 6, 7 and 8. Each program says at its top what it does and how it is called. In their arguments MODEL_DIR is the folder of the published model file,
HARNESS_DIR the folder `runs` of this material (only the writer of the starting states and the program format are used from it), and RUN_CODE_DIR is `code/run`. The Lean programs need the compiled modules of the proof on
LEAN_PATH.

- Kernels and axioms: `code/theorem/build_and_check.sh` compiles everything from nothing, exports the theorems, walks the export for axioms (`walk.py`) and runs two kernels from an empty environment.
- Own evaluator of the eleven layers by the rules of the Lean definitions: `net64.py`. Every rule of the arithmetic on a recorded run: `rec16.py` (recorder), `check_rules.py`, `tail16.py`; single operations: `prims.py`.
- The whole model, all 43 layers, token by token, on programs of its own: `real43.py`; the SHA-256 program on the eleven added layers: `sha_real.py`.
- The official model, executed beside the emulator: `RunOfficial2.lean` with the inputs of `official_in.py`, `official_in2.py`, `official_in3.py`.
- Planted errors: `plant.py`, `plant2.py`, `plant3.py`, started by `plant_all.sh`.
- The draw on an ordinary processor, where a token with probability 0 can come up: `draw_zero.py`.
- What PyTorch runs for one token, operator by operator: `code/operations/trace_ops.py`. Every result of every operator of a whole run, computed again exactly: `lines32.py` with `exact32.py`; the same through all 43 layers and the
  choice of the token: `all43.py`. The counters at ordinary text: `counters.py`. Planted errors: `plant4.py`. The official model with the text buffer: `RunOfficial4.lean`, inputs by `official_in4.py`.
- The chat: recorded with the author's own program (`code/chat/chat_rec.py`), made on the eleven layers with odd programs and long calls (`chat_odd.py`, `chat_long.py`, `chat_border.py`), and then put into the statement, where the official
  model is executed along the tokens (`RunChat.lean`, inputs and planted errors by `make_in.py`). The text of the sums: `SumText.lean`. The author's loader against the states that the theorem asks for: `load_author.py`. Planted errors in the
  definitions: `plant5.py`, `plant6.py`. Every operation of the chat's own way through the layers: `lines32_chat.py` at tokens of the processor, `words32.py` at words, all totals by `results.py`; the compact copy against the published matrices: `compact_check.py`.

**Results.** `data/ten`, `data/run`, `data/theorem`, `data/operations`, `data/chat` have the outputs that the reports quote, file by file.
