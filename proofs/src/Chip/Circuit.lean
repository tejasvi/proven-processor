/-
Chip.Circuit: the tables and the stored units of the processor in the published model.
-/
import Chip.Step
import Chip.Data.All

namespace Chip

open Chip.Data

/-- which column holds which value, for the processor in the published model -/
def T0 : Tabs :=
  ⟨entry slotT, entry oldT, entry levelT, fun l s => bif Nat.blt s 1408 then entry (ownT l) s else 4095⟩

/-- the stored units of the feed-forward part `l`: part 2 is the one of the first layer, part 22 the one of the eleventh -/
def ff : ℕ → List Raw
  | 2 => unpack lits2
  | 4 => unpack lits4
  | 8 => unpack lits8
  | 10 => unpack lits10
  | 12 => unpack lits12
  | 14 => unpack lits14
  | 16 => unpack lits16
  | 18 => unpack lits18
  | 20 => unpack lits20
  | 22 => unpack lits22
  | _ => []

theorem T0_far (l s : ℕ) (h : 1408 ≤ s) : T0.own l s = 4095 := by
  have : Nat.blt s 1408 = false := by
    cases hb : Nat.blt s 1408
    · rfl
    · have : s < 1408 := by simpa [Nat.blt_eq] using hb
      omega
  simp only [T0, this, Bool.cond_false]

end Chip
