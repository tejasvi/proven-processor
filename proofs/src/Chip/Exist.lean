/-
Chip.Exist: the hypotheses of the main theorem can be met.  For every program, every memory and all registers there are loaded states, and from them a greedy run of any
length.
-/
import Chip.Picks
import Chip.Written

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- From every loaded state there is a greedy run without an end: all hypotheses of the main theorem hold for it, at every length. -/
theorem greedy_exists {txt : ℕ → ℕ} (W : Tail txt) (E : M.Env) (s : M.State)
    (ht : ∀ i, i < 512 → (i < 4 ∨ 324 ≤ i) → E.text i = 0) :
    ∃ (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (S : States), (∀ N, Greedily W N ids x S) ∧ ids 3 = idOf ⟨M.fGO, 0⟩ ∧ Loaded E s S := by
  classical
  have hW := picks_exists W
  let pick : ℕ → (ℕ → Col) → ℕ := fun n y => if n = 3 then idOf ⟨M.fGO, 0⟩ else (hW (y 23)).choose
  have R0 : NetTo 2 (fun n => rowCol txt ((fun _ => 0) n)) (fun _ _ _ => 0) (loadS E s) := ⟨fun n _ => Or.inl fun l s => rfl, fun n h3 h2 => by omega⟩
  obtain ⟨ids, x, S, N', old, new⟩ := run_on (rowCol txt) pick (N := 2) le_rfl R0
  refine ⟨ids, x, S, fun N => ⟨⟨N'.before, fun n h3 _ => N'.at' n h3⟩, fun n hn hs => ?_, fun n h3 _ => ?_⟩, ?_, (loaded_exists E s ht).congr fun l j w => (old 2 le_rfl).2.2 l j w⟩
  · exact absurd (fun l s => by rw [(old n (by omega)).2.1]) hs
  · rw [new n (by omega)]
    show Picks W (x n 23) (if n + 1 = 3 then _ else (hW (x n 23)).choose)
    rw [ite_eq_right (by omega)]
    exact (hW (x n 23)).choose_spec
  · have := new 2 le_rfl
    rw [this]; rfl

end Chip
