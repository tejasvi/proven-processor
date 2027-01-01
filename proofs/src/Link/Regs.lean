import Link.Ext

/-!
# The register file

The official model keeps `x1`..`x31` as 31 registers with names; `xval s r` is the value of number `r` (0 for `x0`), `wx s r v` the state after
writing number `r`.  `rX_run`, `wX_run`: this is what the official access functions do.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link

def rg (r : BitVec 5) : regidx := .Regidx r

/-- The name of register number `r` (`r = 0` has none; its entry is not used). -/
def xreg : BitVec 5 → Register
  | 1#5 => x1
  | 2#5 => x2
  | 3#5 => x3
  | 4#5 => x4
  | 5#5 => x5
  | 6#5 => x6
  | 7#5 => x7
  | 8#5 => x8
  | 9#5 => x9
  | 10#5 => x10
  | 11#5 => x11
  | 12#5 => x12
  | 13#5 => x13
  | 14#5 => x14
  | 15#5 => x15
  | 16#5 => x16
  | 17#5 => x17
  | 18#5 => x18
  | 19#5 => x19
  | 20#5 => x20
  | 21#5 => x21
  | 22#5 => x22
  | 23#5 => x23
  | 24#5 => x24
  | 25#5 => x25
  | 26#5 => x26
  | 27#5 => x27
  | 28#5 => x28
  | 29#5 => x29
  | 30#5 => x30
  | _ => x31

theorem all5 (r : BitVec 5) :
    r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 4#5 ∨ r = 5#5 ∨ r = 6#5 ∨ r = 7#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5
    ∨ r = 12#5 ∨ r = 13#5 ∨ r = 14#5 ∨ r = 15#5 ∨ r = 16#5 ∨ r = 17#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5
    ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 ∨ r = 31#5 := by
  revert r; decide

/-- All 32 numbers. -/
macro "each5" r:ident : tactic =>
  `(tactic| (rcases all5 $r with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h))

theorem xreg_type (r : BitVec 5) : RegisterType (xreg r) = BitVec 32 := by each5 r <;> rfl

/-- The number behind a name. -/
def xnum : Register → BitVec 5
  | x1 => 1#5
  | x2 => 2#5
  | x3 => 3#5
  | x4 => 4#5
  | x5 => 5#5
  | x6 => 6#5
  | x7 => 7#5
  | x8 => 8#5
  | x9 => 9#5
  | x10 => 10#5
  | x11 => 11#5
  | x12 => 12#5
  | x13 => 13#5
  | x14 => 14#5
  | x15 => 15#5
  | x16 => 16#5
  | x17 => 17#5
  | x18 => 18#5
  | x19 => 19#5
  | x20 => 20#5
  | x21 => 21#5
  | x22 => 22#5
  | x23 => 23#5
  | x24 => 24#5
  | x25 => 25#5
  | x26 => 26#5
  | x27 => 27#5
  | x28 => 28#5
  | x29 => 29#5
  | x30 => 30#5
  | x31 => 31#5
  | _ => 0#5

theorem xnum_xreg (r : BitVec 5) (h : r ≠ 0#5) : xnum (xreg r) = r := by
  revert r; decide

theorem xreg_ne {r q : BitVec 5} (hr : r ≠ 0#5) (hq : q ≠ 0#5) (h : r ≠ q) : xreg r ≠ xreg q := by
  intro e
  exact h (by rw [← xnum_xreg r hr, ← xnum_xreg q hq, e])

theorem xreg_fixed (r : BitVec 5) : fixed (xreg r) = false := by revert r; decide

/-- The value of register number `r`. -/
def xval (s : OState) (r : BitVec 5) : BitVec 32 := if r = 0#5 then 0#32 else cast (xreg_type r) (val s (xreg r))

/-- The state after writing register number `r`. -/
def wx (s : OState) (r : BitVec 5) (v : BitVec 32) : OState := if r = 0#5 then s else wr s (xreg r) (cast (xreg_type r).symm v)

theorem xval_zero (s : OState) : xval s 0#5 = 0#32 := rfl

theorem xval_wx (s : OState) (r q : BitVec 5) (v : BitVec 32) : xval (wx s r v) q = if q = r ∧ r ≠ 0#5 then v else xval s q := by
  unfold wx
  by_cases hr : r = 0#5
  · simp [hr]
  · by_cases hq : q = 0#5
    · subst hq
      have : ¬ (0#5 = r) := fun e => hr e.symm
      simp [hr, this, xval]
    · by_cases e : q = r
      · subst e
        simp [hr, xval, val_wr_same]
      · have : xreg r ≠ xreg q := xreg_ne hr hq (fun h => e h.symm)
        simp [hr, hq, e, xval, val_wr_ne _ _ this]

/-- Writing a register that is not one of `x1`..`x31` does not change them. -/
theorem xval_wr (s : OState) (r : Register) (v : RegisterType r) (q : BitVec 5) (h : xnum r = 0#5) : xval (wr s r v) q = xval s q := by
  unfold xval
  by_cases hq : q = 0#5
  · simp [hq]
  · have : r ≠ xreg q := by
      intro e
      exact hq (by rw [← xnum_xreg q hq, ← e, h])
    simp [hq, val_wr_ne _ _ this]

theorem xval_wm (s : OState) (a : Nat) (b : BitVec 8) (q : BitVec 5) : xval (wm s a b) q = xval s q := rfl

/-- The other registers do not change when `x1`..`x31` are written. -/
theorem val_wx (s : OState) (r : BitVec 5) (v : BitVec 32) (q : Register) (h : xnum q = 0#5) : val (wx s r v) q = val s q := by
  unfold wx
  by_cases hr : r = 0#5
  · simp [hr]
  · have : xreg r ≠ q := by
      intro e
      exact hr (by rw [← xnum_xreg r hr, e, h])
    simp [hr, val_wr_ne _ _ this]

theorem mem_wx (s : OState) (r : BitVec 5) (v : BitVec 32) : (wx s r v).mem = s.mem := by
  unfold wx; split <;> rfl

theorem Good.wx {s : OState} (h : Good s) (r : BitVec 5) (v : BitVec 32) : Good (wx s r v) := by
  unfold Link.wx; split
  · exact h
  · exact h.wr _ (xreg_fixed r)

theorem rX_run {s : OState} (h : Full s) (r : BitVec 5) : run (rX_bits (rg r)) s = .ok (xval s r) s := by
  each5 r
  · rfl
  all_goals
    unfold rX_bits rX rg
    ev [run_read h]
    first
      | rfl
      | (refine Eq.trans (b := Res.bind (run (readReg _) s) (fun a s' => .ok a s')) rfl ?_; rw [run_read h]; rfl)

theorem callback_run (r : BitVec 5) (v : BitVec 32) (s : OState) : run (xreg_write_callback (rg r) v) s = .ok () s := by
  each5 r <;> rfl

theorem wX_run (s : OState) (r : BitVec 5) (v : BitVec 32) : run (wX_bits (rg r) v) s = .ok () (wx s r v) := by
  each5 r <;> rfl

end Link
