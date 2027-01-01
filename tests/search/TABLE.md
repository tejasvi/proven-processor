# Search for errors over all values: state of every row

Made 2026-12-31T22:34Z by make_table.py from results/. Method and commands: README.md. "All values" = every value of the registers, the immediate, the program counter (word index 0 to 65,535), the memory word, the token before, and n (0 to 62, and 63 with the refresh). A row that rests on samples only says so.

Column Lean: theorems in proofs/src/Chip (file in brackets) about the same part of the circuit, for all values. Most of them state one part of the row; the whole row, in runs of any length, is stated for every instruction except ECALL by run_right (Runs), run_next (Runs), model_runs_program (Main), model_says_next (Main). Their statements were read for this column; this search neither checks their proofs nor rests on them.

Verdicts: **no difference** = none for any value; **difference** = shown by a program; **undecided**; **tested** = samples only.


## Base instructions (RV32I)

| instruction | verdict | positions of the record | solver goals (all unsatisfiable) | how | Lean |
|---|---|---|---|---|---|
| LUI | **no difference** | 24 | 33 | whole circuit from the decoded word to the token code, operands symbolic | res_const (PosRes) |
| AUIPC | **no difference** | 24 | 43 | whole circuit from the decoded word to the token code, operands symbolic | res_const (PosRes) |
| JAL | **no difference** | 31 | 14 | whole circuit from the decoded word to the token code, operands symbolic | Spot.jal (Record), Inv.call (Writes) |
| JALR | **no difference** | 31 | 44 | whole circuit from the decoded word to the token code, operands symbolic | Spot.jalr (Record), Inv.call (Writes) |
| BEQ | **no difference** | 31 | 61 | whole circuit from the decoded word to the token code, operands symbolic | taken_regs (Branch), Spot.taken (Record), Spot.notTaken (Record) |
| BNE | **no difference** | 31 | 60 | whole circuit from the decoded word to the token code, operands symbolic | taken_regs (Branch), Spot.taken (Record), Spot.notTaken (Record) |
| BLT | **no difference** | 31 | 60 | whole circuit from the decoded word to the token code, operands symbolic | taken_regs (Branch), Spot.taken (Record), Spot.notTaken (Record) |
| BGE | **no difference** | 31 | 61 | whole circuit from the decoded word to the token code, operands symbolic | taken_regs (Branch), Spot.taken (Record), Spot.notTaken (Record) |
| BLTU | **no difference** | 31 | 61 | whole circuit from the decoded word to the token code, operands symbolic | taken_regs (Branch), Spot.taken (Record), Spot.notTaken (Record) |
| BGEU | **no difference** | 31 | 60 | whole circuit from the decoded word to the token code, operands symbolic | taken_regs (Branch), Spot.taken (Record), Spot.notTaken (Record) |
| LB | **no difference** | 31 | 106 | whole circuit from the decoded word to the token code, operands symbolic | ld_bits (Loads), SrcSees.ram_load (Sources), SrcSees.ro_load (Sources) |
| LH | **no difference** | 32 | 141 | whole circuit from the decoded word to the token code, operands symbolic | ld_bits (Loads), SrcSees.ram_load (Sources), SrcSees.ro_load (Sources) |
| LW | **no difference** | 33 | 156 | whole circuit from the decoded word to the token code, operands symbolic | ld_bits (Loads), SrcSees.ram_load (Sources), SrcSees.ro_load (Sources) |
| LBU | **no difference** | 31 | 104 | whole circuit from the decoded word to the token code, operands symbolic | ld_bits (Loads), SrcSees.ram_load (Sources), SrcSees.ro_load (Sources) |
| LHU | **no difference** | 32 | 140 | whole circuit from the decoded word to the token code, operands symbolic | ld_bits (Loads), SrcSees.ram_load (Sources), SrcSees.ro_load (Sources) |
| SB | **no difference** | 34 | 114 | whole circuit from the decoded word to the token code, operands symbolic | merge_bits (Loads), Spot.store (Record), Inv.part (Writes) |
| SH | **no difference** | 34 | 124 | whole circuit from the decoded word to the token code, operands symbolic | merge_bits (Loads), Spot.store (Record), Inv.part (Writes) |
| SW | **no difference** | 31 | 85 | whole circuit from the decoded word to the token code, operands symbolic | sd_val (Writes), Spot.sw (Record), Inv.word (Writes) |
| ADDI | **no difference** | 24 | 74 | whole circuit from the decoded word to the token code, operands symbolic | word_ADDI (Compare) |
| SLTI | **no difference** | 22 | 41 | whole circuit from the decoded word to the token code, operands symbolic | word_SUBI (Compare) |
| SLTIU | **no difference** | 22 | 41 | whole circuit from the decoded word to the token code, operands symbolic | word_SUBI (Compare) |
| XORI | **no difference** | 24 | 45 | whole circuit from the decoded word to the token code, operands symbolic | logic_bits (Logic) |
| ORI | **no difference** | 24 | 45 | whole circuit from the decoded word to the token code, operands symbolic | logic_bits (Logic) |
| ANDI | **no difference** | 24 | 45 | whole circuit from the decoded word to the token code, operands symbolic | logic_bits (Logic) |
| SLLI | **no difference** | 24 | 99 | whole circuit from the decoded word to the token code, operands symbolic | shift_bits (Shift) |
| SRLI | **no difference** | 24 | 99 | whole circuit from the decoded word to the token code, operands symbolic | shift_bits (Shift) |
| SRAI | **no difference** | 24 | 109 | whole circuit from the decoded word to the token code, operands symbolic | shift_bits (Shift) |
| ADD | **no difference** | 24 | 74 | whole circuit from the decoded word to the token code, operands symbolic | add_right (TenAll), word_ADD (Compare) |
| SUB | **no difference** | 24 | 75 | whole circuit from the decoded word to the token code, operands symbolic | sub_right (TenAll), word_SUB (Compare) |
| SLL | **no difference** | 24 | 103 | whole circuit from the decoded word to the token code, operands symbolic | sll_right (TenAll) |
| SLT | **no difference** | 22 | 41 | whole circuit from the decoded word to the token code, operands symbolic | slt_right (TenAll) |
| SLTU | **no difference** | 22 | 41 | whole circuit from the decoded word to the token code, operands symbolic | sltu_right (TenAll) |
| XOR | **no difference** | 24 | 45 | whole circuit from the decoded word to the token code, operands symbolic | xor_right (TenAll) |
| SRL | **no difference** | 24 | 103 | whole circuit from the decoded word to the token code, operands symbolic | srl_right (TenAll) |
| SRA | **no difference** | 24 | 109 | whole circuit from the decoded word to the token code, operands symbolic | sra_right (TenAll) |
| OR | **no difference** | 24 | 45 | whole circuit from the decoded word to the token code, operands symbolic | or_right (TenAll) |
| AND | **no difference** | 24 | 45 | whole circuit from the decoded word to the token code, operands symbolic | and_right (TenAll) |
| FENCE | **no difference** | 22 | 8 | whole circuit from the decoded word to the token code, operands symbolic | Spot.fence (Record) |
| ECALL | **no difference** | 31 | 16 | whole circuit from the decoded word to the token code, operands symbolic | outside the Lean runs |
| EBREAK | **no difference** | 31 | 8 | whole circuit from the decoded word to the token code, operands symbolic | fault_marks (Faults), Spot.fault (Record) |
| ILLEGAL | **no difference** | 31 | 8 | whole circuit from the decoded word to the token code, operands symbolic | fault_marks (Faults), Spot.fault (Record) |

## M

| instruction | verdict | positions of the record | solver goals (all unsatisfiable) | how | Lean |
|---|---|---|---|---|---|
| MUL | **no difference** | 24 | 45 | cuts of muldiv.py (all values each) + the record's tokens with symbolic result | word_MUL (MulRight) |
| MULH | **no difference** | 24 | 45 | cuts of muldiv.py (all values each) + the record's tokens with symbolic result | word_MULH (MulRight) |
| MULHSU | **no difference** | 24 | 45 | cuts of muldiv.py (all values each) + the record's tokens with symbolic result | word_MULHSU (MulRight) |
| MULHU | **no difference** | 24 | 45 | cuts of muldiv.py (all values each) + the record's tokens with symbolic result | word_MULHU (MulRight) |
| DIV | **no difference** | 85 | 35 | cuts of muldiv.py (all values each) + the record's tokens with symbolic result | division_by_digits (DivAll), digit_step (DivAll), word_DIV (DivAll) |
| DIVU | **no difference** | 85 | 35 | cuts of muldiv.py (all values each) + the record's tokens with symbolic result | division_by_digits (DivAll), digit_step (DivAll), word_DIV (DivAll) |
| REM | **no difference** | 85 | 35 | cuts of muldiv.py (all values each) + the record's tokens with symbolic result | division_by_digits (DivAll), digit_step (DivAll), word_REM (DivAll) |
| REMU | **no difference** | 85 | 35 | cuts of muldiv.py (all values each) + the record's tokens with symbolic result | division_by_digits (DivAll), digit_step (DivAll), word_REM (DivAll) |

## Zba

| instruction | verdict | positions of the record | solver goals (all unsatisfiable) | how | Lean |
|---|---|---|---|---|---|
| SH1ADD | **no difference** | 24 | 73 | whole circuit from the decoded word to the token code, operands symbolic | shift_bits (Shift), zba_active (Targets) |
| SH2ADD | **no difference** | 24 | 73 | whole circuit from the decoded word to the token code, operands symbolic | shift_bits (Shift), zba_active (Targets) |
| SH3ADD | **no difference** | 24 | 73 | whole circuit from the decoded word to the token code, operands symbolic | shift_bits (Shift), zba_active (Targets) |

## Edge rules

| rule | verdict | class | evidence | Lean |
|---|---|---|---|---|
| division by zero: DIV, DIVU give all ones, REM, REMU give the dividend | **no difference** |  | muldiv.py: b = 0 gives first digit 0, all eight digits 15, sign +; b is symbolic in every step | quotW_zero (DivAll), word_DIV (DivAll), word_REM (DivAll) |
| signed overflow: -2^31 / -1 = -2^31, remainder 0 | **no difference** |  | muldiv.py: sizes and signs for all 64 operand bits | word_DIV (DivAll), word_REM (DivAll) |
| x0 as target (every instruction that writes, also loads, multiplications, divisions) | **no difference** |  | logic.py: rd symbolic, 0 included: the record is NT (a jump keeps J); a load that must stop stops also with rd = x0; tables.py: row 0 does not exist | Spot.noReg (Record) |
| x0 as source | **no difference** |  | tables.py: no register row is asked for slot 0, the read is 0 | file_read (HeadsReg) |
| same register as source and target, store data = base register | **no difference** |  | logic.py takes the three register values as independent, so also equal ones; the write comes with the record's last token | Inv.regs_set (Writes) |
| misaligned loads and stores | **no difference** |  | logic.py: fault 2 / 3 with the 8 digits of the program counter, for all addresses | fault_marks (Faults), Spot.fault (Record) |
| loads and stores outside the memories, addresses that wrap around 2^32 | **no difference** |  | logic.py: fault 4 / 5 for all 2^32 sums of register and immediate; programs/border_*.txt | fault_marks (Faults), Spot.fault (Record) |
| stores into the read-only data, the text buffer, the code memory | **no difference** |  | logic.py: fault 5 | fault_marks (Faults), Spot.fault (Record) |
| loads from 0x8000 to 0x87FF (text buffer) and from the gap up to 0x20000 | **no difference** | note | tables.py: rows 1 to 80 (0x8010 to 0x850F) hold data, the other addresses of the 2 KB read 0 without a fault; from 0x8800 on fault 4 | text_read (HeadsRest), inText_val (Loads) |
| loads from the code memory | **no difference** | note | fault 4 by design: the code memory cannot be read as data | fault_marks (Faults), Spot.fault (Record) |
| jumps and taken branches to any target, offsets at both ends of the range, to the first and the last word | **no difference** |  | logic.py: target symbolic; a target that is misaligned or outside the code memory gives fault 6 at the jump; JALR clears bit 0 | Spot.taken (Record), Spot.jal (Record), Spot.jalr (Record), Inv.goto (Writes), Inv.call (Writes) |
| link value, also in the last word (0x80000) | **no difference** |  | logic.py: link = program counter + 4 for all 65,536 words | link_val (Decode8), w1_bits (Fetch), Inv.call (Writes) |
| running past the last word of the code memory | **difference** | 2 | programs/past_the_end.txt: goes on at the first word instead of stopping; with a refresh due it prints R(0) (programs/past_the_end_refresh.txt); shown on the published model by part (a) |  |
| all immediates, both ends included | **no difference** |  | logic.py: immediates symbolic | imm_word (Fields), boff_word (Fields), jtgt_word (Fields), upper_word (Fields) |
| results that need one, two and three value tokens, at the exact borders 2^14, 2^29 | **no difference** |  | logic.py: the result is symbolic, the record's length is part of the check | valRec_cases (Records), Spot.value (Record) |
| refresh (63 instructions since the last jump) in front of every kind of instruction, and the instruction behind it | **no difference** |  | logic.py: n = 63 with every token before; behind R the instruction is computed again with n = 0 | Spot.refresh (Record) |
| first quotient digit k0, skipped digits | **no difference** |  | muldiv.py: k0 for all pairs of sizes; the skipped digits are 0 | startK_right (DivDigit), k0 (DivDigit) |
| first and last word of the working memory, the read-only data and the code memory | **no difference** |  | tables.py: all addresses, all heads | rom_bytes (RomRead), mem_read (Boundary), drom_bytes (RomRead) |
| the host's pre-decoder (ref.rom_word) on every instruction word | **no difference** on RV32I, M, Zba | 3 (the rest) | decoder.py on all 2^32 words (results/dec_full.json): the two decoders differ only on the machine's own instructions (opcodes 0x0B, 0x2B: 4,358,144 words) and on 1,024 reads of counter and misa registers (0x73), which count as LUI rd, 0 or a constant; with it all branch offsets x all program counters (2^28), all jump offsets x 256 program counters (2^28), all upper immediates x 64 (2^26): equal |  |

## State, counters and runs of any length

| statement | verdict | cases | Lean |
|---|---|---|---|
| program memory: word w of 65,536 is read as its 4 bytes / 256, for every w and any content | holds (finite) | 65536 addresses x 32 x 2 heads x 128 rows | rom_bytes (RomRead) |
| read-only data: the word at address bits 16..2 is read as its 4 bytes / 256, for every address and any content | holds (finite) | 32768 addresses x 16 x 2 heads x 128 rows | drom_bytes (RomRead) |
| RAM read: bit i of the word at address bits 14..2 = column 2+i + column 34+i of its one row, any content | holds (finite) | 8,192 addresses x 32 x 2 heads x 128 rows | mem_read (Boundary) |
| RAM write: the row of the address at t-1, only behind a store, only in the half that ST0/SS0 or ST1/SS1 names | holds (finite) | 8,192 addresses x 5 kinds of instruction x 32 heads | ram_step (HeadsRam), Inv.ram_set (Writes) |
| registers: F0 / V F1 / V V F2 / J write exactly the value (sign-extended) or the link into row rd of all three copies | holds (finite) | 1082112 | file_step (HeadsReg), Inv.regs_set (Writes), Inv.value (Writes) |
| registers: each channel reads the payload bit that belongs to its value bit | holds (form) | 288 |  |
| RAM data: ST writes the data register (block A) and nothing in block B; V V V SS writes the 15 + 15 + 2 bits of the pieces | holds (finite) | 5888 | ram_new (HeadsRam), Inv.word (Writes), Inv.part (Writes) |
| store data = data register, 0 behind a V token (so an SS token writes nothing into block A) | holds (solver) | 32 | sd_val (Writes) |
| anchor: set to the payload of J and R, kept by every other token, always read | holds (form) | 16 | reg_step (HeadsFront), Inv.goto (Writes) |
| flag run: 1 from isGO on, 0 from isHALT on, kept by every other token | holds (form) | 1 | reg_step (HeadsFront) |
| flag arm: 1 from isTCO on, 0 from isTCC on, kept by every other token | holds (form) | 1 | reg_step (HeadsFront) |
| counters: n (instructions since J or R), j (tokens of the record), v (tokens since QS, QD or the record's start) step exactly as named, for every token and every count below 100 | holds (finite) | 6300 | cnt_step (HeadsFront), cnt_reset (HeadsFront), cnt_read (HeadsFront) |
| thermometers n>m (m < 63), j>m (m < 66), v>m (m < 3) are exactly 0 or 1 as named, for every token and every count below 100 | holds (finite) | 277200 | cnt_val (Counters), jt_val (Counters), vt_val (Counters) |
| word index w = (anchor + n) mod 2^16 and link word w + 1 = anchor + n + 1 (17 bits), all 65,536 x 64 pairs | holds (solver) | 22 free bits | w_bits (Fetch), w1_bits (Fetch) |
| decoder: 59 instruction flags, 93 register flags and 25 field bits, for all 256 values of each byte | holds (finite) | 45056 | uop_val (Decode8), rd_val (Decode8), rs1_val (Decode8), rs2_val (Decode8), rb_val (Decode8) |
| quotient rows: with nd digits so far the outputs are the record's digits 0..nd-1, right-aligned, 0 above | holds (form) | 288 | quo_val (HeadsQuo), quo_step (HeadsQuo) |
| number of digits so far nd = j - 1 - v, for all j <= 66, v <= 3 | holds (finite) | 2144 | nd_val (Fetch) |
| text buffer: rows 1..80 (0x8010..0x850F) are read bit by bit, every other address below 2^16 reads 0; written only by captured text | holds (finite) | 16,384 addresses x 128 rows | text_read (HeadsRest) |
| text buffer: a machine token never captures (cap.w = 0) | holds (solver) | 1 | capw_val (Counters) |
| long-number digits: written only at BD tokens, which no instruction of this search produces | holds (form) | 16 |  |
| every written row gets its constant 2^24 (a counter's data row gets none) | holds (form) | 103 |  |
| tokens that open a write gate: F0 F1 F2 J the registers, ST SS the memory, J R the anchor, QD the quotient, GO HALT the run flag, all the counters; never: program memory, read-only data, text buffer, digit registers, armed flag | holds (finite) | 103 heads x 18 kinds of token |  |
| tokens that halve or clear a state: only on the four counters | holds (finite) | 103 heads x 18 kinds of token |  |
| digit registers: port 2 asks for no row and no key is formed in these instructions | holds (solver) | 6784 | dig_zero (HeadsRest) |
| digit registers: port 1 asks for row j, one row (j <= 63) | holds (form) | 4 |  |
| the graph of positions: 64 counts x tokens; n stays in 0..63, j <= 11, v <= 9 | holds (finite) | 570 nodes between records, 661989 steps |  |
| every reachable position (instruction, j, v, token, refresh due) was checked for all values by logic.py | holds (finite) | 1521 | run_right (Runs), run_next (Runs) |
| what the register rows take from F0(v) / V F1 / V V F2 is v again | holds (solver) | 32 free bits | valRec_cases (Records) |
| the start: the snapshot that the public host code writes satisfies I1 to I6 (random machine states: tested, not proved) | holds (tested) | 6 states, 639534 rows and words |  |
| lowest and highest value of all 2,918 circuit values | holds | RANGES.tsv (2,954 lines: lowest, highest, step, significant bits, how known, seen in runs); ROWS.tsv the same for all 148,126 stored rows | |
| kept proofs: every goal of logic.py, muldiv.py and the program counter as a CNF file | holds | results/proofs.tsv: 55 of 55 unsatisfiable by a second solver (CaDiCaL 3.1.1), all 55 proofs checked by drat-trim | |

## Multiplication and division, the cuts

| step | verdict | cases |
|---|---|---|
| p_ij = a_i * b_j (or q_i * b_j for a division), 0 <= p_ij <= 225 | holds (finite) | 1310720 |
| hi_ij = p_ij // 16 for 0 <= p_ij <= 225 | holds (finite) | 14464 |
| correction digits: a31 * (15 - b_j), b31 * (15 - a_j), plus a31 + b31 (0 when the operand is unsigned) | holds (finite) | 3096 |
| carry of every column = floor(column / 16), columns at most 249 | holds (finite) | 4234 |
| generate / propagate / digit bits of (digit + carry) in the instruction's mode, all 0 in the other modes | holds (finite) | 83328 |
| offsets of the 8 columns of A - Q B: [16, 47, 77, 107, 137, 167, 197, 227], their sum with weights 16^k is 0 mod 2^32 | holds (form) | 8 |
| sum of columns * 16^k = sum p_ij 16^(i+j) + 2^32 * (sum (ca_j + cb_j) 16^j + plus1) | holds (form) | 81 |
| remainder columns: A + Q B mod 2^32 | holds (form) | 76 |
| remainder columns: A - Q B mod 2^32 | holds (form) | 76 |
| the 64 result bits = sum of (digit sums) * 16^k mod 2^64, for all digit sums 0..30; every bit is 0 or 1 | holds (solver) | 80 free bits |
| DIV: signs of a and b, b = 0, sign of the quotient, abs(b) - 1 or b, sizes of a and abs(b) | holds (solver) | 64 free bits |
| DIV: signed quotient = Q or -Q mod 2^32 | holds (solver) | 96 free bits |
| DIV: the part of abs(a) that is divided at digit k, for k = 0..7 and none | holds (solver) | 9 x 32 free bits |
| DIVU: signs of a and b, b = 0, sign of the quotient, abs(b) - 1 or b, sizes of a and abs(b) | holds (solver) | 64 free bits |
| DIVU: signed quotient = Q or -Q mod 2^32 | holds (solver) | 96 free bits |
| DIVU: the part of abs(a) that is divided at digit k, for k = 0..7 and none | holds (solver) | 9 x 32 free bits |
| REM: signs of a and b, b = 0, sign of the quotient, abs(b) - 1 or b, sizes of a and abs(b) | holds (solver) | 64 free bits |
| REM: signed quotient = Q or -Q mod 2^32 | holds (solver) | 96 free bits |
| REM: the part of abs(a) that is divided at digit k, for k = 0..7 and none | holds (solver) | 9 x 32 free bits |
| REMU: signs of a and b, b = 0, sign of the quotient, abs(b) - 1 or b, sizes of a and abs(b) | holds (solver) | 64 free bits |
| REMU: signed quotient = Q or -Q mod 2^32 | holds (solver) | 96 free bits |
| REMU: the part of abs(a) that is divided at digit k, for k = 0..7 and none | holds (solver) | 9 x 32 free bits |
| ADD: signs of a and b, b = 0, sign of the quotient, abs(b) - 1 or b, sizes of a and abs(b) | holds (solver) | 64 free bits |
| ADD: signed quotient = Q or -Q mod 2^32 | holds (solver) | 96 free bits |
| ADD: the part of abs(a) that is divided at digit k, for k = 0..7 and none | holds (solver) | 9 x 32 free bits |
| MUL: signs of a and b, b = 0, sign of the quotient, abs(b) - 1 or b, sizes of a and abs(b) | holds (solver) | 64 free bits |
| MUL: signed quotient = Q or -Q mod 2^32 | holds (solver) | 96 free bits |
| MUL: the part of abs(a) that is divided at digit k, for k = 0..7 and none | holds (solver) | 9 x 32 free bits |
| k0 = 7 - (hex digits of a) + (hex digits of b, or of abs(b) - 1), kept in 0..8, 0 for b = 0; the skipped digits are 0 | holds (finite) | 162 |
| Q digit * abs(b) digit and its two hex digits | holds (finite) | 41433 |
| high digit of m * (abs(b) digit), m = 1..15 | holds (finite) | 1823 |
| carries of the 10 columns of (abs(a) >> 4s) - 16 Q abs(b) - m abs(b) + offset, m = 1..15: floor(column / 16) | holds (finite) | 22140 |
| generate / propagate / top bits of the column digits plus carries; offsets [16, 47, 77, 107, 137, 167, 197, 227, 225, 193] | holds (finite) | 6930 |
| the offsets with weights 16^i are 0 mod 2^40 | holds (form) | 10 |
| columns * 16^i add up to (abs(a) >> 4s) - 16 Q abs(b) - m abs(b) mod 2^40, m = 1..15 | holds (form) | 1830 |
| neg_m = bit 39 of the sum, for all digit sums, m = 1..15; every neg_m is 0 or 1 | holds (solver) | 15 x 50 free bits |
| bits of q as signed sums of the comparisons (the form used by the output units is checked in logic.py) | holds (finite) | 64 |
| (abs(a) >> 4s) - 16 Q abs(b) - m abs(b) lies in [-15 abs(b), 16 abs(b)) and 16 * 2^32 < 2^39; 15 steps of abs(b) <= 2^32 are shorter than 2^39 | holds (form) | 2 |

## Runs on samples (exact evaluator against the reference, both my own)

- 1,077,120 pairs of border values, all register instructions, shifts, comparisons, branches, M and Zba (3.6 million tokens): 0 differences (logs/edge.*.log)
- 511,851 instructions of random valid programs (896,980 tokens, runs up to 4,000 instructions, 3,494 refreshes, 242 fault records): 0 differences (logs/fuzz.*.log)
- changed circuits (negative controls, controls.py): 533 decided; 140 'difference' (131 confirmed by running the solver's example, 9 concern a value that need not change a token); 389 'no difference', none of them contradicted by 400 border and random states each; 234 more given up after 40 seconds
- 254,694 more random instructions (459,337 tokens) while the lowest and highest values were recorded: 0 differences, no value outside its proved range
- the two writings of the instruction set (spec.py, isa.h): 78,000 records compared, 0 different

## Differences found

- Class 1 (wrong result for a valid program): none.
- Class 2 (missing fault): one, the program counter wraps from the last word of the code memory to the first (word index of 16 bits).

## Outside, and said so

- Opcode 0x0F: every encoding counts as FENCE (NT), the reserved ones too. Counter registers read 0 (the host replaces the read by LUI rd, 0). ECALL: a7 = 1 prints a byte, a7 = 93 halts, anything else is fault 7.
- The machine's own instructions for long numbers (opcodes 0x0B and 0x2B) and the text bridge.
