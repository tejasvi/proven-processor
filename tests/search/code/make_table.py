"""TABLE.md from the result files.      usage: make_table.py RESULTS_DIR NOTES.json OUT.md LEAN_SOURCE_DIR

The Lean column names theorems of the Lean development that state the same row; a name is printed only if a theorem of that name stands in
the sources. This search does not check them and does not rest on them."""
import glob
import json
import os
import re
import sys
import time

res, notes, out, lean = sys.argv[1:5]
WHERE = {}
for f in glob.glob(f"{lean}/*.lean"):
    for nm in re.findall(r"^(?:private )?theorem ([\w.']+)", open(f).read(), re.M):
        WHERE.setdefault(nm, os.path.basename(f)[:-5])
lost = []


def th(names):
    """The names that exist, with their files."""
    r = []
    for nm in names.split():
        if nm in WHERE:
            r.append(f"{nm} ({WHERE[nm]})")
        else:
            lost.append(nm)
    return ", ".join(r)


LEAN = {}
for ops, names in (("ADD", "add_right word_ADD"), ("SUB", "sub_right word_SUB"), ("AND", "and_right"), ("OR", "or_right"), ("XOR", "xor_right"), ("SLL", "sll_right"),
                   ("SRL", "srl_right"), ("SRA", "sra_right"), ("SLT", "slt_right"), ("SLTU", "sltu_right"), ("ADDI", "word_ADDI"), ("SLTI SLTIU", "word_SUBI"),
                   ("XORI ORI ANDI", "logic_bits"), ("SLLI SRLI SRAI", "shift_bits"), ("LB LH LW LBU LHU", "ld_bits SrcSees.ram_load SrcSees.ro_load"),
                   ("SB SH", "merge_bits Spot.store Inv.part"), ("SW", "sd_val Spot.sw Inv.word"),
                   ("BEQ BNE BLT BGE BLTU BGEU", "taken_regs Spot.taken Spot.notTaken"), ("JAL", "Spot.jal Inv.call"), ("JALR", "Spot.jalr Inv.call"), ("FENCE", "Spot.fence"),
                   ("EBREAK ILLEGAL", "fault_marks Spot.fault"), ("LUI AUIPC", "res_const"), ("MUL", "word_MUL"), ("MULH", "word_MULH"), ("MULHSU", "word_MULHSU"),
                   ("MULHU", "word_MULHU"), ("DIV DIVU", "division_by_digits digit_step word_DIV"), ("REM REMU", "division_by_digits digit_step word_REM"),
                   ("SH1ADD SH2ADD SH3ADD", "shift_bits zba_active")):
    for op in ops.split():
        LEAN[op] = names
STATE = {"program memory: word": "rom_bytes", "read-only data: the word": "drom_bytes", "RAM read": "mem_read", "RAM write": "ram_step Inv.ram_set",
         "registers: F0": "file_step Inv.regs_set Inv.value", "RAM data": "ram_new Inv.word Inv.part", "store data": "sd_val", "anchor": "reg_step Inv.goto",
         "flag": "reg_step", "counters": "cnt_step cnt_reset cnt_read", "thermometers": "cnt_val jt_val vt_val", "word index": "w_bits w1_bits",
         "decoder": "uop_val rd_val rs1_val rs2_val rb_val", "quotient rows": "quo_val quo_step", "number of digits": "nd_val", "text buffer: rows": "text_read",
         "text buffer: a machine": "capw_val", "digit registers: port 2": "dig_zero", "every reachable position": "run_right run_next", "what the register rows take": "valRec_cases"}


def cell(t):
    """No bars inside a table's cell: |a| becomes abs(a), other bars a stroke."""
    return re.sub(r"\|([ab])\|", r"abs(\1)", t).replace("|", "/")


def state_lean(t):
    return next((th(v) for k, v in STATE.items() if t.startswith(k)), "")


J = lambda f: json.load(open(f"{res}/{f}")) if os.path.exists(f"{res}/{f}") else None
N = json.load(open(notes))
L = {os.path.basename(f)[:-5]: json.load(open(f)) for f in glob.glob(f"{res}/logic/*.json")}
md, tb, iv = J("out_muldiv.json"), J("out_tables.json"), J("out_invariant.json")
M = "MUL MULH MULHSU MULHU DIV DIVU REM REMU".split()
G = [("Base instructions (RV32I)", "LUI AUIPC JAL JALR BEQ BNE BLT BGE BLTU BGEU LB LH LW LBU LHU SB SH SW ADDI SLTI SLTIU XORI ORI ANDI SLLI SRLI SRAI ADD "
      "SUB SLL SLT SLTU XOR SRL SRA OR AND FENCE ECALL EBREAK ILLEGAL".split()), ("M", M), ("Zba", ["SH1ADD", "SH2ADD", "SH3ADD"])]
o = [f"# Search for errors over all values: state of every row\n\nMade {time.strftime('%Y-%m-%dT%H:%MZ', time.gmtime())} by make_table.py from results/. "
     "Method and commands: README.md. \"All values\" = every value of the registers, the immediate, the program counter (word index 0 to 65,535), "
     "the memory word, the token before, and n (0 to 62, and 63 with the refresh). A row that rests on samples only says so.\n",
     "Column Lean: theorems in proofs/src/Chip (file in brackets) about the same part of the circuit, for all values. Most of them state one part of the row; the "
     "whole row, in runs of any length, is stated for every instruction except ECALL by " + th("run_right run_next model_runs_program model_says_next")
     + ". Their statements were read for this column; this search neither checks their proofs nor rests on them.\n",
     "Verdicts: **no difference** = none for any value; **difference** = shown by a program; **undecided**; **tested** = samples only.\n"]
for title, ops in G:
    o.append(f"\n## {title}\n\n| instruction | verdict | positions of the record | solver goals (all unsatisfiable) | how | Lean |\n|---|---|---|---|---|---|")
    for op in ops:
        r = L.get(op)
        if not r:
            o.append(f"| {op} | undecided | | | not run yet | |")
            continue
        s = r["summary"]
        ok = s["result"].startswith("no")
        how = "whole circuit from the decoded word to the token code, operands symbolic"
        if op in M:
            ok = ok and md and md["result"] == "all steps hold"
            how = "cuts of muldiv.py (all values each) + the record's tokens with symbolic result"
        o.append(f"| {op} | {'**no difference**' if ok else '**DIFFERENCE**'} | {s['positions']} | {s['goals']} | {how} | {th(LEAN[op]) if op in LEAN else 'outside the Lean runs'} |")
o.append("\n## Edge rules\n\n| rule | verdict | class | evidence | Lean |\n|---|---|---|---|---|")
o += [f"| {r['rule']} | {r['verdict']} | {r.get('class', '')} | {r['evidence']} | {th(r.get('lean', ''))} |" for r in N["edges"]]
o.append("\n## State, counters and runs of any length\n\n| statement | verdict | cases | Lean |\n|---|---|---|---|")
for f in (tb, iv):
    for s in (f or {"steps": []})["steps"]:
        o.append(f"| {cell(s['step'])} | {'holds' if s['ok'] else 'FAILS'} ({s['kind']}) | {s['cases']} | {state_lean(s['step'])} |")
o += [f"| {r['rule']} | {r['verdict']} | {r['evidence']} | |" for r in N["runs"]]
o.append("\n## Multiplication and division, the cuts\n\n| step | verdict | cases |\n|---|---|---|")
o += [f"| {cell(s['step'])} | {'holds' if s['ok'] else 'FAILS'} ({s['kind']}) | {s['cases']} |" for s in (md or {"steps": []})["steps"]]
o.append("\n## Runs on samples (exact evaluator against the reference, both my own)\n")
o += [f"- {x}" for x in N["samples"]]
o.append("\n## Differences found\n")
o += [f"- {x}" for x in N["differences"]]
o.append("\n## Outside, and said so\n")
o += [f"- {x}" for x in N["outside"]]
text = "\n".join(o) + "\n"
open(out, "w").write(text)
print("theorem names not found:", sorted(set(lost)) or "none")
