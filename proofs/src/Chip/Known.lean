/-
Chip.Known: the tokens that exist, and that every token of a record is one of them.
-/
import Chip.Machine

namespace Chip

open M (Tok Word)

/-- the number of payloads of each family; the families from 12 on are single tokens -/
def famSize (f : ℕ) : ℕ :=
  if f < 3 then 32768 else if f = 3 then 4 else if f < 6 then 65536 else if f = 6 then 512 else if f = 7 then 8 else if f < 10 then 16
  else if f = 10 then 128 else if f = 11 then 256 else 1

/-- the token exists: its family is one of the twenty and its payload is in range -/
def Known (t : Tok) : Prop := t.fam < 20 ∧ t.pay < famSize t.fam
instance (t : Tok) : Decidable (Known t) := by unfold Known; infer_instance

theorem famSize_le : ∀ f, f < 20 → famSize f ≤ 65536 := by decide

/-- a token of family `f` exists when its payload is below the number of its payloads -/
theorem known_of {f p k : ℕ} (hf : f < 20) (hk : famSize f = k) (hp : p < k) : Known ⟨f, p⟩ := ⟨hf, by rw [hk]; exact hp⟩

/-- the pieces of a value -/
theorem valRec_known (v : Word) : ∀ t ∈ M.valRec v, Known t := by
  have hv := v.isLt
  have m : ∀ x : ℕ, x % 32768 < 32768 := fun x => Nat.mod_lt _ (by norm_num)
  have a : ∀ x : ℕ, Known ⟨M.fF0, x % 32768⟩ := fun x => known_of (by decide) rfl (m x)
  have b : ∀ x : ℕ, Known ⟨M.fV, x % 32768⟩ := fun x => known_of (by decide) rfl (m x)
  have c : ∀ x : ℕ, Known ⟨M.fF1, x % 32768⟩ := fun x => known_of (by decide) rfl (m x)
  have d : Known ⟨M.fF2, v.toNat / 1073741824⟩ := known_of (k := 4) (by decide) rfl (by omega)
  intro t ht
  unfold M.valRec at ht
  split_ifs at ht <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  · rw [ht]; exact a _
  · rcases ht with rfl | rfl
    · exact b _
    · exact c _
  · rcases ht with rfl | rfl | rfl
    · exact b _
    · exact b _
    · exact d

/-- the record of a fault, for the numbers 0 to 7 -/
theorem faultRec_known {c : ℕ} (hc : c < 8) (pc : ℕ) : ∀ t ∈ M.faultRec c pc, Known t := by
  intro t ht
  unfold M.faultRec at ht
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | ⟨i, _, rfl⟩ | rfl
  · exact known_of (by decide) rfl hc
  · exact known_of (by decide) rfl (Nat.mod_lt _ (by norm_num))
  · decide

end Chip
