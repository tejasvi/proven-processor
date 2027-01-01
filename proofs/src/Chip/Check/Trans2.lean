/-
Chip.Check.Trans2: the kernel checks for all parts in front of the last one that a column keeps its value, gets a new one that is placed there, or (part 2, the
columns of the token's own code) is emptied.
-/
import Chip.NetTrace

namespace Chip.Check

/-- the check for the parts `lo … lo + n - 1` -/
def transAll (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => chkTransC T0 (codeCol lo) lo 62 1346 && transAll (lo + 1) n

theorem transAll_sound {lo n : ℕ} (h : transAll lo n = true) (l : ℕ) (h1 : lo ≤ l) (h2 : l < lo + n) : chkTransC T0 (codeCol l) l 62 1346 = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [transAll, Bool.and_eq_true] at h
    by_cases e : l = lo
    · subst e; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem transA : transAll 1 11 = true := by decide +kernel
theorem transB : transAll 12 10 = true := by decide +kernel

end Chip.Check
