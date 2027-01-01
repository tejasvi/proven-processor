import LeanRV32DExecutable
import Step32

/-!
# Running the official model: states, registers and the rules of evaluation

The official model is a program in a state monad.  This file gives names to its states and the equations by which a run of the model is
evaluated step by step: reading and writing a register, sequencing, early return.
-/

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1

namespace Link

/-- The states of the official model. -/
abbrev OState := SequentialState RegisterType trivialChoiceSource

/-- The result of a run: a value and a new state, or an error of the model. -/
abbrev Res (α : Type) := EStateM.Result (Sail.Error exception) OState α

def zeroReg (r : Register) : RegisterType r := by cases r <;> exact default

/-- The value of register `r` (with a default if the name is missing). -/
def val (s : OState) (r : Register) : RegisterType r := (s.regs.get? r).getD (zeroReg r)

/-- Every register name is present. -/
def Full (s : OState) : Prop := ∀ r, (s.regs.get? r).isSome = true

/-- The state after writing register `r`. -/
def wr (s : OState) (r : Register) (v : RegisterType r) : OState := { s with regs := s.regs.insert r v }

/-- The state after writing a byte of the memory. -/
def wm (s : OState) (a : Nat) (b : BitVec 8) : OState := { s with mem := s.mem.insert a b }

theorem val_wr_same (s : OState) (r : Register) (v : RegisterType r) : val (wr s r v) r = v := by
  simp [val, wr]

theorem val_wr_ne (s : OState) {r q : Register} (v : RegisterType r) (h : r ≠ q) : val (wr s r v) q = val s q := by
  simp [val, wr, Std.ExtDHashMap.get?_insert, h]

theorem val_wm (s : OState) (a : Nat) (b : BitVec 8) (r : Register) : val (wm s a b) r = val s r := rfl

theorem mem_wr (s : OState) (r : Register) (v : RegisterType r) : (wr s r v).mem = s.mem := rfl

theorem Full.wr {s : OState} (h : Full s) (r : Register) (v : RegisterType r) : Full (wr s r v) := by
  intro q
  by_cases hq : r = q
  · subst hq; simp [Link.wr]
  · simp [Link.wr, Std.ExtDHashMap.get?_insert, hq, h q]

theorem Full.wm {s : OState} (h : Full s) (a : Nat) (b : BitVec 8) : Full (wm s a b) := h

/-- A run of the model from a state. -/
def run {α : Type} (m : SailM α) (s : OState) : Res α := EStateM.run m s

/-- A run of a block with early return: the value is `.ok a` (go on) or `.error (.inr e)` (returned early). -/
def runE {ε α : Type} (m : SailME ε α) (s : OState) : Res (Except (Sail.Error exception ⊕ ε) α) := EStateM.run (ExceptT.run m) s

/-! ## Sequencing of results -/

section
variable {α β ε : Type}

/-- Going on after a result. -/
def Res.bind (r : Res α) (f : α → OState → Res β) : Res β :=
  match r with
  | .ok a s => f a s
  | .error e s => .error e s

theorem bind_ok (a : α) (s : OState) (f : α → OState → Res β) : Res.bind (.ok a s) f = f a s := rfl
theorem bind_error (e) (s : OState) (f : α → OState → Res β) : Res.bind (.error e s) f = .error e s := rfl
/-- Only the first part is evaluated before the rest is looked at. -/
theorem bind_congr' {r r' : Res α} (h : r = r') (f : α → OState → Res β) : Res.bind r f = Res.bind r' f := by rw [h]

/-- The same with early return. -/
def Res.bindE (r : Res (Except (Sail.Error exception ⊕ ε) α)) (f : α → OState → Res (Except (Sail.Error exception ⊕ ε) β)) :
    Res (Except (Sail.Error exception ⊕ ε) β) :=
  match r with
  | .ok (.ok a) s => f a s
  | .ok (.error e) s => .ok (.error e) s
  | .error e s => .error e s

theorem bindE_ok (a : α) (s : OState) (f : α → OState → Res (Except (Sail.Error exception ⊕ ε) β)) :
    Res.bindE (.ok (.ok a) s) f = f a s := rfl
theorem bindE_ret (e) (s : OState) (f : α → OState → Res (Except (Sail.Error exception ⊕ ε) β)) :
    Res.bindE (.ok (.error e) s) f = .ok (.error e) s := rfl
theorem bindE_error (e) (s : OState) (f : α → OState → Res (Except (Sail.Error exception ⊕ ε) β)) :
    Res.bindE (.error e s) f = .error e s := rfl
theorem bindE_congr' {r r' : Res (Except (Sail.Error exception ⊕ ε) α)} (h : r = r')
    (f : α → OState → Res (Except (Sail.Error exception ⊕ ε) β)) : Res.bindE r f = Res.bindE r' f := by rw [h]

/-- A plain result inside a block with early return. -/
def Res.lift (r : Res α) : Res (Except (Sail.Error exception ⊕ ε) α) :=
  match r with
  | .ok a s => .ok (.ok a) s
  | .error e s => .error e s
theorem lift_ok (a : α) (s : OState) : Res.lift (ε := ε) (.ok a s) = .ok (.ok a) s := rfl
theorem lift_error (e) (s : OState) : Res.lift (ε := ε) (α := α) (.error e s) = .error e s := rfl

/-- The end of a block with early return. -/
def Res.finish (r : Res (Except (Sail.Error exception ⊕ α) α)) : Res α :=
  match r with
  | .ok (.ok a) s => .ok a s
  | .ok (.error (.inr a)) s => .ok a s
  | .ok (.error (.inl e)) s => .error e s
  | .error e s => .error e s
theorem finish_ok (a : α) (s : OState) : Res.finish (.ok (.ok a) s) = .ok a s := rfl
theorem finish_ret (a : α) (s : OState) : Res.finish (.ok (.error (.inr a)) s) = .ok a s := rfl
theorem finish_error (e) (s : OState) : Res.finish (α := α) (.error e s) = .error e s := rfl

/-! ## Evaluation in `SailM` -/

theorem run_pure (a : α) (s : OState) : run (pure a) s = .ok a s := rfl

theorem run_id (m : SailM α) (s : OState) : run (id m) s = run m s := rfl

theorem run_bind (m : SailM α) (f : α → SailM β) (s : OState) : run (m >>= f) s = Res.bind (run m s) (fun a s' => run (f a) s') := by
  show EStateM.bind m f s = _
  unfold EStateM.bind Res.bind run EStateM.run
  cases m s <;> rfl

theorem run_map (f : α → β) (m : SailM α) (s : OState) : run (f <$> m) s = Res.bind (run m s) (fun a s' => .ok (f a) s') := by
  show EStateM.map f m s = _
  unfold EStateM.map Res.bind run EStateM.run
  cases m s <;> rfl

theorem run_read {s : OState} (h : Full s) (r : Register) : run (readReg r) s = .ok (val s r) s := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h r)
  unfold LeanRV32DExecutable.readReg PreSail.readReg
  have hg : run (get : SailM OState) s = .ok s s := rfl
  rw [run_bind, hg, bind_ok, hv]
  simp [val, hv, run_pure]

theorem run_write (r : Register) (v : RegisterType r) (s : OState) : run (writeReg r v) s = .ok () (wr s r v) := rfl

theorem run_assert (p : Bool) (m : String) (s : OState) :
    run (LeanRV32DExecutable.assert p m) s = if p = true then .ok () s else .error (.Assertion m) s := by
  cases p <;> rfl

theorem run_ite (c : Prop) [Decidable c] (a b : SailM α) (s : OState) :
    run (if c then a else b) s = if c then run a s else run b s := by split <;> rfl

theorem run_dite (c : Prop) [Decidable c] (a : c → SailM α) (b : ¬c → SailM α) (s : OState) :
    run (if h : c then a h else b h) s = if h : c then run (a h) s else run (b h) s := by split <;> rfl

/-! ## Evaluation with early return (`SailME`) -/

theorem runE_pure (a : α) (s : OState) : runE (ε := ε) (pure a) s = .ok (.ok a) s := rfl

theorem runE_id (m : SailME ε α) (s : OState) : runE (id m) s = runE m s := rfl

theorem runE_bind (m : SailME ε α) (f : α → SailME ε β) (s : OState) :
    runE (m >>= f) s = Res.bindE (runE m s) (fun a s' => runE (f a) s') := by
  show run (ExceptT.run m >>= ExceptT.bindCont f) s = _
  rw [run_bind]
  show Res.bind (runE m s) _ = _
  unfold Res.bind Res.bindE
  cases runE m s with
  | ok a s' => cases a <;> rfl
  | error e s' => rfl

theorem runE_lift (m : SailM α) (s : OState) : runE (ε := ε) (liftM m) s = Res.lift (run m s) := by
  show run (Except.ok <$> m) s = _
  rw [run_map]
  unfold Res.bind Res.lift
  cases run m s <;> rfl

theorem runE_throw (e : ε) (s : OState) : runE (α := α) (SailME.throw e) s = .ok (.error (.inr e)) s := rfl

theorem runE_ite (c : Prop) [Decidable c] (a b : SailME ε α) (s : OState) :
    runE (if c then a else b) s = if c then runE a s else runE b s := by split <;> rfl

theorem run_early (m : SailME α α) (s : OState) : run (SailME.run m) s = Res.finish (runE m s) := by
  unfold SailME.run PreSail.PreSailME.run
  rw [run_bind]
  show Res.bind (runE m s) _ = _
  unfold Res.bind Res.finish
  cases runE m s with
  | ok a s' =>
    cases a with
    | ok a => rfl
    | error e => cases e <;> rfl
  | error e s' => rfl

end

/-! ## Evaluating from the head

`simp` normally rewrites the innermost terms first.  For a run of a long program that would mean to rewrite everything that comes later before the
first instruction is known.  The rules below are used from the outside (`↓`), and a `match` directly under `run` is decided first. -/

open Lean Meta in
/-- One step at the head of a program: a `let`, a function applied to its argument, or a `match` with a known subject. -/
def headStep? (m : Lean.Expr) : Lean.Meta.MetaM (Option Lean.Expr) := do
  match m with
  | .letE _ _ v b _ => return some (b.instantiate1 v)
  | .mdata _ m => return some m
  | _ =>
    if m.isHeadBetaTarget then return some m.headBeta
    match (← reduceMatcher? m) with
    | .reduced m' => return some m'
    | _ => return none

open Lean Meta Simp in
/-- Head steps directly under `run`. -/
dsimproc_decl reduceRunMatch (run _ _) := fun e => do
  let_expr Link.run a m s := e | return .continue
  match (← headStep? m) with
  | some m' => return .visit (mkApp3 e.getAppFn a m' s)
  | none => return .continue

open Lean Meta Simp in
/-- Head steps directly under `runE`. -/
dsimproc_decl reduceRunEMatch (runE _ _) := fun e => do
  let_expr Link.runE ε a m s := e | return .continue
  match (← headStep? m) with
  | some m' => return .visit (mkApp4 e.getAppFn ε a m' s)
  | none => return .continue

/-- Evaluates a closed Boolean term (a table look-up at a literal) by computation. -/
def evalBool (e : Lean.Expr) : Lean.Meta.MetaM Lean.Meta.Simp.DStep := do
  if e.hasFVar || e.hasMVar then return .continue
  let v ← Lean.Meta.whnfD e
  if v.isConstOf ``Bool.true || v.isConstOf ``Bool.false then return .done v else return .continue

end Link
