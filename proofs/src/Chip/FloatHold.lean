/-
Chip.FloatHold: in the tables of bits (registers, data memory, program counter and others) the states of the running model are the exact ones, number by number.
-/
import Chip.FloatAtt

namespace Chip

/-- the value head exists and has output rows -/
def liveB (l j w : ℕ) : Bool := Nat.blt w 2 && !cntHead l j && match (hd l)[j]? with
  | none => false
  | some h => !(kind (10 + w) h).isEmpty

theorem liveB_sound {l j w : ℕ} (h : liveB l j w = true) : Live l j w ∧ cntHead l j = false := by
  unfold liveB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  refine ⟨⟨by simpa [Nat.blt_eq] using a, ?_⟩, b⟩
  split at c
  · simp at c
  · rename_i g hg
    exact ⟨g, hg, fun e => by rw [e] at c; simp at c⟩

theorem live1 : ([0, 4, 5].all fun j => liveB 1 j 0) = true := by decide +kernel
theorem live9 : ((List.range 3).all fun j => liveB 9 j 0) = true ∧ ((List.range 4).all fun j => (List.range 2).all fun w => liveB 9 (3 + j) w) = true := by decide +kernel
theorem live11 : ((List.range 8).all fun j => (List.range 2).all fun w => liveB 11 j w) = true := by decide +kernel
theorem live13 : ((List.range 16).all fun j => (List.range 2).all fun w => liveB 13 j w) = true := by decide +kernel
theorem live15 : ((List.range 16).all fun j => (List.range 2).all fun w => liveB 15 j w) = true := by decide +kernel
theorem live19 : ((List.range 2).all fun w => liveB 19 0 w) = true := by decide +kernel

/-- every table of bits belongs to a value head of the file -/
theorem bitTable_live {l j w : ℕ} (h : BitTable l j w) : Live l j w ∧ cntHead l j = false ∧ ¬(l = 5 ∨ l = 7 ∨ l = 17) ∧ l < 22 ∧ l % 2 = 1 := by
  have two : ∀ {l J j w : ℕ}, ((List.range J).all fun j => (List.range 2).all fun w => liveB l j w) = true → j < J → w < 2 → liveB l j w = true := by
    intro l J j w h h1 h2
    exact List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_range.mpr h1)) w (List.mem_range.mpr h2)
  have fin : ∀ {l j w : ℕ}, liveB l j w = true → ¬(l = 5 ∨ l = 7 ∨ l = 17) → l < 22 → l % 2 = 1 → Live l j w ∧ cntHead l j = false ∧ ¬(l = 5 ∨ l = 7 ∨ l = 17) ∧ l < 22 ∧ l % 2 = 1 :=
    fun h a b c => ⟨(liveB_sound h).1, (liveB_sound h).2, a, b, c⟩
  rcases h with ⟨rfl, hj, rfl⟩ | ⟨rfl, ⟨hj, rfl⟩ | ⟨h3, h7, hw⟩⟩ | ⟨rfl, hj, hw⟩ | ⟨rfl | rfl, hj, hw⟩ | ⟨rfl, rfl, hw⟩
  · exact fin (List.all_eq_true.mp live1 j (by simp; omega)) (by omega) (by norm_num) (by norm_num)
  · exact fin (List.all_eq_true.mp live9.1 j (List.mem_range.mpr hj)) (by omega) (by norm_num) (by norm_num)
  · have := List.all_eq_true.mp (List.all_eq_true.mp live9.2 (j - 3) (List.mem_range.mpr (by omega))) w (List.mem_range.mpr hw)
    rw [show 3 + (j - 3) = j by omega] at this
    exact fin this (by omega) (by norm_num) (by norm_num)
  · exact fin (two live11 hj hw) (by omega) (by norm_num) (by norm_num)
  · exact fin (two live13 hj hw) (by omega) (by norm_num) (by norm_num)
  · exact fin (two live15 hj hw) (by omega) (by norm_num) (by norm_num)
  · exact fin (List.all_eq_true.mp live19 w (List.mem_range.mpr hw)) (by omega) (by norm_num) (by norm_num)

/-- in a table of bits the running model holds the exact numbers -/
theorem kept_bits {l j w : ℕ} (hb : BitTable l j w) {S T : St} (h : Kept l j w S T) : ∀ r c, r < 128 → c < 128 → T r c = S r c := by
  obtain ⟨a, b, c, _⟩ := bitTable_live hb
  have := h a
  rw [b, ite_eq_right (by simp), ite_eq_right c] at this
  exact this.2

end Chip
