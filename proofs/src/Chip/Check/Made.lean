/-
Chip.Check.Made: the kernel checks that every output of the named heads goes to the column of its value, and that the values the attention parts write stand where
the tables say.
-/
import Chip.NetTrace

namespace Chip.Check

theorem made1 : chkMade T0 1 heads1 = true := by decide +kernel
theorem made3 : chkMade T0 3 heads3 = true := by decide +kernel
theorem made5 : chkMade T0 5 heads5 = true := by decide +kernel
theorem made7 : chkMade T0 7 heads7 = true := by decide +kernel
theorem made9 : chkMade T0 9 heads9 = true := by decide +kernel
theorem made11 : chkMade T0 11 heads11 = true := by decide +kernel
theorem made13 : chkMade T0 13 heads13 = true := by decide +kernel
theorem made15 : chkMade T0 15 heads15 = true := by decide +kernel
theorem made17 : chkMade T0 17 heads17 = true := by decide +kernel
theorem made19 : chkMade T0 19 heads19 = true := by decide +kernel

/-- the values `lo … lo + n - 1` are written by part `l` into columns that were empty (`old = 4095`) or held the value `old v` -/
def chkDest (l : ℕ) (old : ℕ → ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => Nat.beq (T0.level lo) (l + 1) && Nat.beq (T0.own (l + 1) (T0.slot lo)) lo && Nat.beq (T0.own l (T0.slot lo)) (old lo) && Nat.ble 62 (T0.slot lo) &&
      chkDest l old (lo + 1) n

theorem chkDest_sound {l : ℕ} {old : ℕ → ℕ} {lo n : ℕ} (h : chkDest l old lo n = true) (v : ℕ) (h1 : lo ≤ v) (h2 : v < lo + n) :
    T0.level v = l + 1 ∧ T0.own (l + 1) (T0.slot v) = v ∧ T0.own l (T0.slot v) = old v ∧ 62 ≤ T0.slot v := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [chkDest, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
    by_cases hv : v = lo
    · subst hv; exact ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b, Nat.eq_of_beq_eq_true c, Nat.le_of_ble_eq_true d⟩
    · exact ih e (by omega) (by omega)

theorem dest1 : chkDest 1 (fun _ => 4095) 286 19 = true := by decide +kernel
theorem dest1' : chkDest 1 (fun _ => 4095) 437 2 = true := by decide +kernel
theorem dest3 : chkDest 3 (fun _ => 4095) 440 1 = true := by decide +kernel
theorem dest5 : chkDest 5 (fun _ => 4095) 2918 4 = true := by decide +kernel
theorem dest7 : chkDest 7 (fun v => 2918 + (v - 562)) 562 4 = true := by decide +kernel
theorem dest9 : chkDest 9 (fun _ => 4095) 761 128 = true := by decide +kernel
theorem dest11 : chkDest 11 (fun _ => 4095) 1087 64 = true := by decide +kernel
theorem dest13 : chkDest 13 (fun _ => 4095) 2922 32 = true := by decide +kernel
theorem dest15 : chkDest 15 (fun v => 2922 + (v - 2689)) 2689 32 = true := by decide +kernel
theorem dest17 : chkDest 17 (fun _ => 4095) 2721 4 = true := by decide +kernel
theorem dest19 : chkDest 19 (fun _ => 4095) 2757 32 = true := by decide +kernel

/-- the values of the vocabulary rows stand in their columns before the first part -/
def chkTok : ℕ → Bool
  | 0 => true
  | n + 1 => (Nat.beq n 0 || (Nat.beq (T0.level n) 1 && Nat.beq (T0.own 1 (T0.slot n)) n)) && chkTok n
theorem chkTok_sound {n : ℕ} (h : chkTok n = true) (v : ℕ) (h0 : v ≠ 0) (hv : v < n) : T0.level v = 1 ∧ T0.own 1 (T0.slot v) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [chkTok, Bool.and_eq_true, Bool.or_eq_true] at h
    by_cases e : v = n
    · subst e
      rcases h.1 with h | h
      · exact absurd (Nat.eq_of_beq_eq_true h) h0
      · exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
    · exact ih h.2 (by omega)
theorem tok286 : chkTok 286 = true := by decide +kernel

end Chip.Check
