/-
Chip.Picks: the part behind the machine's layers always gives a next token, and there are models with the stored numbers of the file.

For any layers, any head and any machine columns there are streams through all layers, a factor of the last norm and a row with the greatest score (`picks_exists`).  And any
original model, that is any numbers in the original columns, together with the stored numbers of the file in the machine columns is a `Tail` (`tailOf`).
-/
import Chip.Main

open scoped BigOperators

namespace Chip

/-! ### a row with the greatest score -/

/-- whatever the machine columns hold, one of the 478,656 rows has the greatest score: the model always says a next token -/
theorem picks_exists {txt : ℕ → ℕ} (W : Tail txt) (y : Col) : ∃ r, Picks W y r := by
  obtain ⟨w, hw⟩ := passAll_exists W.layers (behind y)
  obtain ⟨n, hn⟩ := norm_exists w
  obtain ⟨r, hr, hm⟩ := Finset.exists_max_image (Finset.range 478656) (score W.out n w) ⟨0, Finset.mem_range.mpr (by norm_num)⟩
  exact ⟨r, Finset.mem_range.mp hr, w, n, hw, hn, fun r' h => hm r' (Finset.mem_range.mpr h)⟩

/-! ### a model with the stored numbers -/

/-- the sigmoid, cut to 0 at -512 -/
noncomputable def sigm (y : ℝ) : ℝ := if y ≤ -512 then 0 else 1 / (1 + Real.exp (-y))

/-- the SiLU with the same cut -/
noncomputable def silu (y : ℝ) : ℝ := y * sigm y

theorem shuts_sigm : Shuts sigm := fun _ h => ite_eq_left h
theorem shuts_silu : Shuts silu := fun y h => by unfold silu; rw [shuts_sigm y h, mul_zero]

/-- any original layer, with the numbers that the file holds in the machine columns -/
noncomputable def shutLayer (L : Layer) : Layer where
  gain1 k := if k = 2776 then 0 else L.gain1 k
  gate i k := if k < 2560 then L.gate i k else if k - 2560 = 216 then -65 / 4 else 0
  out := L.out
  gain2 := L.gain2
  ffGate i k := if k < 2560 then L.ffGate i k else 0
  ffUp i k := if k < 2560 then L.ffUp i k else 0
  down := L.down

theorem muted_shutLayer (L : Layer) : Muted (shutLayer L) where
  gain := by simp only [shutLayer, ite_true]
  gate i _ s _ := by simp only [shutLayer]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  ffGate i _ s _ := by simp only [shutLayer]; rw [ite_eq_right (by omega)]
  ffUp i _ s _ := by simp only [shutLayer]; rw [ite_eq_right (by omega)]

/-- any original last norm and any original rows, with the numbers that the file holds in the machine columns -/
noncomputable def storedHead (txt : ℕ → ℕ) (O : Out) : Out where
  gain k := if k < 2560 then O.gain k else (fun s : ℕ => if 194 ≤ s ∧ s < 215 then 2 ^ 20 else if s = 217 then 2 ^ 60 else -1) (k - 2560)
  row r k := if k < 2560 then O.row r k else ((val16 (vrow txt r (k - 2560)) : ℚ) : ℝ)

theorem stored_storedHead (txt : ℕ → ℕ) (O : Out) : Stored txt (storedHead txt O) where
  gain s _ := by simp only [storedHead]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  row r _ s _ := by simp only [storedHead]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The part of a whole model behind the machine's layers: any original layers (`true` a recurrent layer, which gates with the SiLU, `false` a full attention layer, which gates with the
sigmoid), any original last norm and rows, and in the machine columns the numbers of the file. -/
noncomputable def tailOf (txt : ℕ → ℕ) (Ls : List (Layer × Bool)) (O : Out) : Tail txt where
  layers := Ls.map fun l => (shutLayer l.1, if l.2 = true then silu else sigm, silu)
  muted l hl := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
    refine ⟨muted_shutLayer _, ?_⟩
    dsimp only
    split_ifs
    · exact shuts_silu
    · exact shuts_sigm
  out := storedHead txt O
  stored := stored_storedHead txt O

/-- for every table of the text tokens there is such a part with 32 layers -/
theorem tail_exists (txt : ℕ → ℕ) : ∃ W : Tail txt, W.layers.length = 32 :=
  ⟨tailOf txt ((List.replicate 8 [true, true, true, false]).flatten.map fun b => (⟨0, 0, 0, 0, 0, 0, 0⟩, b)) ⟨0, 0⟩, by simp [tailOf]⟩

end Chip
