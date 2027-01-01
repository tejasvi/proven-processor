import LibRiscv
import ChatServes
import ChatClean
import ChatHello
import ChatCalc
import ChatTotal
import ChatCalcCall
import ChatOnce
open Lean

/-- the constants of our own modules that the statements of these theorems rest on: through types and the bodies of definitions, never through a proof -/
def under (env : Environment) (roots : List Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut todo : Array Name := #[]
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    | none => false
    | some i => let m := env.header.moduleNames[i.toNat]!; (`Chip).isPrefixOf m || m == `Step32 || (`Link).isPrefixOf m || m == `Official || m == `Riscv || m == `RiscvFloat || m == `LibRiscv || (toString m).startsWith "Chat" || (`Calc).isPrefixOf m || (`Adder).isPrefixOf m
  for r in roots do
    match env.find? r with
    | some c => for n in c.type.getUsedConstants do todo := todo.push n
    | none => pure ()
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n || !ours n then continue
    seen := seen.insert n
    match env.find? n with
    | none => continue
    | some c =>
      match c with
      | .thmInfo _ => continue
      | .defnInfo d => out := out.push n; for k in d.type.getUsedConstants ++ d.value.getUsedConstants do todo := todo.push k
      | .opaqueInfo d => out := out.push n; for k in d.type.getUsedConstants ++ d.value.getUsedConstants do todo := todo.push k
      | .inductInfo d =>
        out := out.push n
        for k in d.type.getUsedConstants do todo := todo.push k
        for c in d.ctors do
          match env.find? c with
          | some ci => for k in ci.type.getUsedConstants do todo := todo.push k
          | none => pure ()
      | .ctorInfo d => todo := todo.push d.induct
      | .recInfo d => for k in d.all do todo := todo.push k
      | _ => for k in c.type.getUsedConstants do todo := todo.push k
  return out

def lines' (roots : List Name) (names : Bool) : MetaM Unit := do
  let env ← getEnv
  let l := under env roots
  let mut by' : Std.TreeMap String (Std.TreeMap Nat (Nat × Name)) := {}
  for n in l do
    if n.isInternalDetail then continue
    match env.getModuleIdxFor? n with
    | some i =>
      let m := toString env.header.moduleNames[i.toNat]!
      match ← findDeclarationRanges? n with
      | some r =>
        -- a field of a structure lies inside the structure
        unless env.isProjectionFn n do by' := by'.insert m ((by'.getD m {}).insert r.range.pos.line (r.range.endPos.line, n))
      | none => pure ()
    | none => pure ()
  let mut total := 0
  let mut data := 0
  let mut defs := 0
  for (m, a) in by'.toList do
    let k := a.toList.foldl (fun s (b, e, _) => s + (e - b + 1)) 0
    if (`Chip.Data).isPrefixOf m.toName then data := data + k else
      total := total + k
      defs := defs + a.size
      IO.println s!"{m}: {a.size} definitions, {k} lines{if names then ": " ++ ", ".intercalate (a.toList.map fun (_, _, n) => toString n) else ""}"
  IO.println s!"in all {defs} definitions on {total} lines; the data: {data} lines"

run_meta do IO.println "\n-------- a single run, computed by a library: library_runs_riscv, library_ends_riscv, library_serves_riscv"
run_meta lines' [`Chip.library_runs_riscv, `Chip.library_ends_riscv, `Chip.library_serves_riscv] true
run_meta do IO.println "\n-------- the chat: chat_serves_riscv"
run_meta lines' [`Chip.chat_serves_riscv] true
run_meta do IO.println "\n-------- the chat without a condition on the program, and the calculator: chat_serves_faultless, calculator_serves_riscv, calculator_call_serves, calculator_call_exists, calculator_call_tokens"
run_meta lines' [`Chip.chat_serves_faultless, `Chip.calculator_serves_riscv, `Chip.calculator_call_serves, `Chip.calculator_call_exists, `Chip.calculator_call_tokens] true
run_meta do IO.println "\n-------- the program that adds: sum_serves, sum_total, sum_no_fault, sum_chat, sum_once, reply_two, reply_right"
run_meta lines' [`Chip.sum_serves, `Chip.sum_total, `Chip.sum_no_fault, `Chip.sum_chat, `Chip.sum_once, `Chip.reply_two, `Chip.reply_right] true
run_meta do IO.println "\n-------- the three together: a single run, the chat with the calculator, the sum: library_runs_riscv, library_ends_riscv, library_serves_riscv, chat_serves_riscv, chat_serves_faultless, calculator_serves_riscv, calculator_call_serves, sum_serves, sum_total, reply_right"
run_meta lines' [`Chip.library_runs_riscv, `Chip.library_ends_riscv, `Chip.library_serves_riscv, `Chip.chat_serves_riscv, `Chip.chat_serves_faultless, `Chip.calculator_serves_riscv, `Chip.calculator_call_serves, `Chip.sum_serves, `Chip.sum_total, `Chip.reply_right] true
run_meta do IO.println "\n-------- a single run under the rules in between: published_model_runs_riscv, published_model_ends_riscv, published_model_serves_riscv"
run_meta lines' [`Chip.published_model_runs_riscv, `Chip.published_model_ends_riscv, `Chip.published_model_serves_riscv] true
run_meta do IO.println "\n-------- a single run in exact arithmetic: model_runs_riscv, model_ends_riscv, model_serves_riscv"
run_meta lines' [`Chip.model_runs_riscv, `Chip.model_ends_riscv, `Chip.model_serves_riscv] true
run_meta do IO.println "\n-------- later calls in one conversation, in exact arithmetic: call_runs_riscv, call_ends_riscv, call_serves_riscv"
run_meta lines' [`Chip.call_runs_riscv, `Chip.call_ends_riscv, `Chip.call_serves_riscv] true
