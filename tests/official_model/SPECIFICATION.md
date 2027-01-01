# The official RISC-V specification in Lean 4: choice, version, meaning of one step

## 1. Choice

The specification is the official formal model of RISC-V International, its Sail source itself, unchanged, translated into Lean 4 by the released compiler, for 32 bit. None of the Lean translations that were published before fits: the large one is
for 64 bit only, and the 32-bit one is made from a changed source.

| candidate (state of December 2026) | what it is | why not / why |
|---|---|---|
| opencompl/sail-riscv-lean, 51c635c4 | generated every day from the newest source, RV64 with all extensions | 64 bit; 75 axioms in its support file |
| axiom-crypto/sail-riscv-lean, 82afed87 | RV32, no axioms | made from a changed source (own program memory, own instructions, changed step function); no Zba |
| opencompl/riscv-lean, 10895ccb | hand-written RV64 semantics of single instructions with proofs against the translation | 64 bit; no decoder, no memory, no step |
| **riscv/sail-riscv, release 0.14.1**, own translation | the official model; its build has targets for Lean, also for RV32 | **chosen** |

- Source: github.com/riscv/sail-riscv, release **0.14.1**, commit `e4b243f4eb5d1ed05bbbc030ad338c2a32c45d72`, BSD-2-Clause.
- Compiler: Sail **0.20.3**, the released Linux program (github.com/rems-project/sail, tag 0.20.3-binary, archive sha256 `8d7cd75624ece407d7001ad32905a13ae111d5cc1a055404f21510e113207e3f`).
- Runtime library of the translation: github.com/rems-project/lean-sail, tag **v10**, commit `e4745c82fe329f162700020dcd31da6b342473b9`.
- Lean 4.35.0-rc3, the version of the proofs.

*Why not the newest release 0.17.1?* The released compiler cannot translate it to Lean (an "Unsupported register type" in the debug triggers that came after 0.14.1). The instructions of the theorems did not change since: `mext_insts.sail` and
`zba_insts.sail` are the same word for word; `base_insts.sail` and `jalr_seq.sail` differ only in `mret`, `sret`, `wfi`, an event counter in `fence`, one more field in the record of an exception, and the place where `jalr` updates the landing-pad
state of an extension that is off here.

## 2. How it is generated

`../../proofs/official/regenerate.sh` runs the compiler with the flags of the official target `generated_lean_executable_rv32d` and compares the result with the text in the proofs, byte by byte. Inputs that a user of the official model is meant to set:
- **Configuration file** (`../../proofs/official/rv32im_zba.json`). `default_config.py` fills the official template for RV32 as the official build does; `machine_config.py` changes 108 settings, listed one by one in `rv32im_zba.changes.txt`: all
  extensions off except M and Zba (and Ziccif, which only says that an aligned instruction word is fetched with one read); no supervisor and no user mode; no entries for physical memory protection; no timers and no interrupt sources; 32 address bits;
  misaligned loads and stores raise the misaligned exception; and the memory map of the machine, four regions; every other address raises an access fault:

  | addresses | region | allowed |
  |---|---|---|
  | 0x00000 to 0x07FFF | 32 KB of RAM | loads, stores |
  | 0x08000 to 0x08FFF | the page with the text buffer. The buffer is its first half, 2 KB; only the host writes it, between two runs. The second half is empty | loads |
  | 0x20000 to 0x3FFFF | 128 KB of read-only data | loads |
  | 0x40000 to 0x7FFFF | 256 KB of code | instruction fetch |

  The official model refuses a region that does not end on a boundary of 4 KB; that is why the second region is larger than the buffer.
- **Module list**: `I_insts`, `M_insts`, `Zba`, `Zifencei`, `postlude` (the step), and the modules that the model's own start-up asks for (`Zicsr_insts`, `Zicntr`, `Zkr`, `Sscofpmf`, `Ssqosid`, `Zicbom_insts`, `Zicboz`, `Zicfiss_regs`, `Zaamo`,
  `Zimop`); the extensions behind these ten are off in the configuration, so their instructions are illegal. Every clause of the official decoder in a module that is left out has a condition on an extension that is off (407 clauses, read in the source); the
  full official emulator agrees on all classes of words (`README.md`).
- **Partial functions** (`--lean-partial-function`, 8 names): the walk through page tables. Lean does not accept the measure that the source gives for its recursion. Without address translation these functions are never called.

The generated text is not touched: 128 files, 65,977 lines, no `sorry`, no axiom. For Lean 4.34 and later the runtime library needs a small addition at its end (`../../proofs/official/lean435_repair.lean.txt`: two notation rules and one instance).

Nobody has proven that the compiler's Lean output means the same as the Sail source. The official project runs the standard test programs of the base instructions through its Lean output (64 bit); the tests in this folder do more for this configuration.

## 3. What one step is

`try_step (step_no : Nat) (exit_wait : Bool) : SailM Bool` "performs the fetch-decode-execute for an instruction". `SailM` is a state monad: a function from a state to a result and a new state, or an error of the model itself. In order: refresh the
pending-interrupt bits; decide whether the retired-instruction counter will count; look for an interrupt; **fetch** (alignment, address translation, memory attributes, read of 4 bytes); **decode** (`encdec_backwards`, a chain of about 50 patterns); set
`nextPC` to PC + 4; **execute** (may change `nextPC`); if it trapped, write `mcause`, `mepc`, `mtval`, `mstatus` and set `nextPC` to the trap vector; copy `nextPC` to `PC`; count. Between the steps the official main loop may let the clock tick.

The state: a map from 207 register names to values, a map from addresses to bytes, and the memory attributes of the configuration. Faults are traps, visible as `mcause`, `mepc` and the jump to `mtvec`.

`../../proofs/src/Link/State.lean` (`Good`) says which official states the theorems speak about. It asks:
- machine mode, and interrupts off (`mstatus.MIE` = 0);
- the extension M on in `misa` (this register can be written in the official model, and with M off `mul` is illegal there);
- loads and stores with the privilege of machine mode (`mstatus.MPRV` = 0);
- the processor active, not waiting after `wfi`; no landing pad expected (`elp` = 0), and no address for the simulator's host interface;
- the memory regions of the configuration;
- traps in direct mode, and the trap vector outside the code memory.

Everything else may hold anything. The official start-up reaches such a state from any register contents (`../../proofs/src/Link/Start.lean`, `boot_good`): it leaves all of this as the list asks, except for the address of the trap vector, which it
does not touch. A real program would set it with its first instructions; that it lies outside the code memory is the one condition on the start.

## 4. What is left out, and how the theorems say it

*Runs are compared as long as the official program counter stays inside the code memory.* This one condition excludes every exception before the last step, `ecall` (treated in a theorem of its own), instructions on control registers, the machine's own
instructions, and a run past the last word of the code memory. The other condition (`NoPriv`) is that no executed word is `mret` or `wfi`, and that no instruction loads from 0x8800 to 0x8FFF, the empty half of the page with the text buffer: there
the official model lets the load through, and the machine raises an access fault.

- *A jump out of the code memory*: officially the jump is done, with its link register, and the next fetch faults, `mepc` = the target. The machine stops at the jump and names the address of the jump.
- *Running past the last word* (0x7FFFC): officially the next step raises an instruction access fault, `mepc` = 0x80000. The published machine goes on at 0x40000 without a fault: the one real difference that was found.
- *The end by an exception*: compared are the machine's fault record and the official state right after the step that traps.

| fault | official `mcause` | cause in the machine's record |
|---|---|---|
| illegal instruction | 2 | 0 |
| breakpoint (`ebreak`) | 3 | 1 |
| load address misaligned | 4 | 2 |
| store address misaligned | 6 | 3 |
| load access fault | 5 | 4 |
| store access fault | 7 | 5 |
| jump target misaligned (at the jump) | 0 | 6 |
| jump out of the code memory | 1, at the next fetch, `mepc` = target | 6, at the jump |
| environment call | 11 | none |

*Between two runs* the machine's states keep the text that the model writes: the first 16 bytes of each piece, in the rows 1 to 80 of the buffer. The official model knows nothing of this, so the host writes the same 2 KB into its memory (`putText`
in `../../proofs/src/Official.lean`); then both begin the next run in the same state.

*Printing.* In a chat a program prints a character with the environment call number 1. The official model raises the exception of the call, as for every `ecall`; the host writes the character that register a0 names and returns to the instruction
behind the call, with the same registers and the same memory (`Returned` in the same file, and the rule `print` of `OfficialChat` in `../../proofs/src/ChatRiscv.lean`). Which character this is, the official model does not say; it is an
agreement between the program and its host.

Outside by choice: supervisor and user mode, address translation, physical memory protection, interrupts, timers, debug triggers, caches and weak memory order.
