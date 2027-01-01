/-
Chip.ChatZeros: products that are 0.  The chat program runs the eleven layers either as modules of the library, whose rows have all 3,968 products, or with a copy that leaves most stored zeros out.  Both give the same possible results,
and both are described by the stored numbers that are not 0.
-/
import Chip.Lib32

open scoped BigOperators

namespace Chip

/-- a list of zeros adds up to 0 -/
theorem Sum32.zeros {op : ℚ → ℚ → Prop} : ∀ {ts : List ℚ}, (∀ t ∈ ts, t = 0) → Sum32 op ts 0
  | [], _ => .none
  | t :: ts, h => by
    have a : Sum32 op [t] 0 := by rw [h t List.mem_cons_self]; exact .one 0
    have := a.add (Sum32.zeros fun u hu => h u (List.mem_cons_of_mem _ hu))
    rwa [add_zero, List.singleton_append] at this

/-- **Products that are 0 may stand in a sum or be left out**: the same results are possible, for every operation that gives 0 for 0. -/
theorem Sum32.without_zeros {op : ℚ → ℚ → Prop} (h0 : ∀ y, op 0 y → y = 0) {ts : List ℚ} {s : ℚ} : Sum32 op ts s ↔ Sum32 op (ts.filter fun t => decide (t ≠ 0)) s := by
  constructor
  · intro h
    induction h with
    | none => exact .none
    | one t =>
      by_cases h : t = 0
      · subst h; exact .none
      · rw [List.filter_cons_of_pos (by simpa using h)]; exact .one t
    | @prod t y o =>
      by_cases h : t = 0
      · subst h; rw [h0 y o]; exact .none
      · rw [List.filter_cons_of_pos (by simpa using h)]; exact .prod o
    | add _ _ iha ihb => rw [List.filter_append]; exact iha.add ihb
    | radd _ _ x y o iha ihb => rw [List.filter_append]; exact iha.radd ihb x y o
    | order p _ ih => exact ih.order (p.filter _)
  · intro h
    have z : Sum32 op (ts.filter fun t => !decide (t ≠ 0)) 0 := Sum32.zeros fun t ht => by
      have := (List.mem_filter.mp ht).2
      simpa using this
    have := h.add z
    rw [add_zero] at this
    exact this.order (List.filter_append_perm _ _)

/-- a 32-bit operation gives 0 for 0 -/
theorem lim_zero (y : ℚ) (h : Lim Op32 0 y) : y = 0 := by
  have := (h.inside (Or.inl rfl)).close
  simpa using this

/-- **So a row of a matrix gives the same possible results from its stored numbers alone, from a block, and from the full row.** -/
theorem LibRow.same {a b : List ℚ} (h : (a.filter fun t => decide (t ≠ 0)).Perm (b.filter fun t => decide (t ≠ 0))) (out : ℚ) : LibRow a out ↔ LibRow b out := by
  constructor
  · rintro ⟨s, hs, e⟩; exact ⟨s, (Sum32.without_zeros lim_zero).mpr (((Sum32.without_zeros lim_zero).mp hs).order h), e⟩
  · rintro ⟨s, hs, e⟩; exact ⟨s, (Sum32.without_zeros lim_zero).mpr (((Sum32.without_zeros lim_zero).mp hs).order h.symm), e⟩

end Chip
