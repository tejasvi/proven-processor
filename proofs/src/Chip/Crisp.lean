/-
Chip.Crisp: at every position of a run, every gate, key and query of every attention head is sharp.  So the short rules of `Net` (a chosen row is overwritten, the chosen rows are added, the write
gate is open or shut, the state keeps everything, half or nothing) are what the layer itself computes in exact arithmetic.
-/
import Chip.Site
import Chip.Clean

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the read side of a head at a position: every query is 128 or at most -128, at most two rows are chosen, and every output gate is a whole multiple of 128, at most 128 -/
structure ReadCrisp (σ : Vals) (n : ℕ) (h : HD) : Prop where
  query : ∀ c ∈ h.q, Sharp (chv σ n c)
  two : (rowsOn σ n h.q).length ≤ 2
  gates : ∀ v ∈ h.vh, ∀ p ∈ v.z, ∃ z : ℤ, ev (σ n) p.2 = 128 * z ∧ z ≤ 1

/-- the write side: the write gate is 128 or at most -128, the decay number is one of three, and when the gate is open, every key is sharp, at most one row is chosen, the constants of
the new row are 0 or 2^24, and its other channels are whole multiples of 128, at most 128 -/
structure WriteCrisp (σ : Vals) (n : ℕ) (h : HD) : Prop where
  write : ∀ v ∈ h.vh, Sharp (ev (σ n) v.b)
  decay : ∀ v ∈ h.vh, ev (σ n) v.a = 0 ∨ ev (σ n) v.a = 110 ∨ ev (σ n) v.a = 238
  key : ∀ v ∈ h.vh, 0 < ev (σ n) v.b → (∀ c ∈ h.k, Sharp (chv σ n c)) ∧ (rowsOn σ n h.k).length ≤ 1
  value : ∀ v ∈ h.vh, 0 < ev (σ n) v.b → ∀ c ∈ v.v, (c.i < 2 → chv σ n c = 0 ∨ chv σ n c = 16777216) ∧ (2 ≤ c.i → ∃ z : ℤ, chv σ n c = 128 * z ∧ z ≤ 1)

/-! ### general facts -/

theorem sharp_lit {y : ℚ} (h : Lit y) : Sharp (256 * y - 128) := by
  obtain ⟨z, hz, h1⟩ := h
  rcases (by omega : z = 1 ∨ z ≤ 0) with rfl | h0
  · left; rw [hz]; norm_num
  · right; rw [hz]; have : (z : ℚ) ≤ 0 := by exact_mod_cast h0
    linarith
theorem sharp_gateB {σ : Val} (h0 : σ 0 = 1) {g : Form} (h : Lit (ev σ g)) : Sharp (ev σ (gateB g)) := by rw [ev_gateB h0]; exact sharp_lit h
theorem shut_gateB {σ : Val} (h0 : σ 0 = 1) {g : Form} (h : ev σ g ≤ 0) : ¬0 < ev σ (gateB g) := by rw [ev_gateB h0]; intro hh; linarith
theorem sharp_always {σ : Val} (h0 : σ 0 = 1) : Sharp (ev σ always) := by left; unfold always; rw [ev_cst _ h0]; norm_num
theorem lit_B (p : Prop) [Decidable p] : Lit (B p) := Lit.b _
theorem mem_tab {α : Type} {m : ℕ} {f : ℕ → α} {x : α} (h : x ∈ tab m f) : ∃ i, i < m ∧ f i = x := by
  rw [tab_eq] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

/-- of a list of selecting channels at most one is open when at most one of the forms can be 1 -/
theorem rows_le_one {σ : Vals} {n m : ℕ} (c : ℕ → Ch) (g : ℕ → ℕ) (y : ℕ → ℚ) (hi : ∀ i, i < m → (c i).i = g i) (hy : ∀ i, i < m → chv σ n (c i) = 256 * y i - 128)
    (hl : ∀ i, i < m → Lit (y i)) (h1 : ∀ i j, i < m → j < m → y i = 1 → y j = 1 → i = j) : (rowsOn σ n (tab m c)).length ≤ 1 := by
  by_cases h : ∃ i, i < m ∧ y i = 1
  · obtain ⟨i, him, hi1⟩ := h
    rw [rowsOn_one c g y hi hy hl i him fun j hj => ⟨fun h => h1 j i hj him h hi1, fun h => by rw [h]; exact hi1⟩]; simp
  · rw [rowsOn_none c g y hi hy hl fun i him h' => h ⟨i, him, h'⟩]; simp

/-- a gate that is 128 times a sum of literals -/
theorem gate_and {σ : Val} (h0 : σ 0 = 1) (l : List Form) (h : ∀ f ∈ l, Lit (ev σ f)) : ∃ z : ℤ, ev σ (smul 128 (andPre l)) = 128 * z ∧ z ≤ 1 := by
  obtain ⟨z, hz, h1⟩ := (ev_andPre h0 l h).1
  exact ⟨z, by rw [ev_smul, hz]; push_cast; ring, h1⟩
theorem gate_one {σ : Val} (h0 : σ 0 = 1) : ∃ z : ℤ, ev σ (cst 128) = 128 * z ∧ z ≤ 1 := ⟨1, by rw [ev_cst _ h0]; norm_num, le_rfl⟩
theorem ref_vals {σ : Vals} {n : ℕ} {e : Form} (h : ev (σ n) e = 0 ∨ ev (σ n) e = 1) : ∀ c ∈ refCh e, c.i < 2 ∧ (chv σ n c = 0 ∨ chv σ n c = 16777216) := by
  intro c hc
  unfold refCh at hc
  have val : ∀ i, chv σ n ⟨i, smul 16777216 e, [1, 0, 0, 0]⟩ = 16777216 * ev (σ n) e := fun i => by rw [chv_now, ev_smul]; push_cast; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> refine ⟨by norm_num, ?_⟩ <;> rw [val] <;> rcases h with h | h <;> rw [h] <;> simp

/-! ### the pieces of a value -/

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S)
include T

/-- the marks of the families at any position, also in front of the start -/
theorem any_marks (n : ℕ) : ∃ f : ℕ, (∀ k, k < 20 → σ n (k + 1) = B (f = k)) ∧ ∀ i, i < 15 → ∃ b : Bool, σ n (21 + i) = B (f = 0 ∧ b = true) := by
  by_cases hn : 3 ≤ n
  · refine ⟨(tok n).fam, fun k hk => ?_, fun i hi => ⟨(tok n).pay.testBit i, ?_⟩⟩
    · have := T.fam hn k hk; rwa [ev_dim] at this
    · have := T.payV hn i hi; unfold pV at this; rwa [ev_dim] at this
  · exact (T.start n (by omega)).marks

/-- the difference form of a piece is 0 or 1 at every position -/
theorem piece01 {last : Form} (hl : last = isF1 ∨ last = isF2 ∨ last = isSS0 ++ isSS1) (n i : ℕ) (hi : i < 15) : ∃ z : ℤ, ev (σ n) (pieceF last i) = z ∧ 0 ≤ z ∧ z ≤ 1 := by
  obtain ⟨f, h1, h2⟩ := any_marks T n
  obtain ⟨b, hb⟩ := h2 i hi
  have eV : ev (σ n) isV = B (f = 0) := by unfold isV; rw [ev_dim]; exact h1 0 (by norm_num)
  have eP : ev (σ n) (pV i) = B (f = 0 ∧ b = true) := by unfold pV; rw [ev_dim]; exact hb
  have eL : ∃ y : ℤ, ev (σ n) last = y ∧ 0 ≤ y ∧ y ≤ 1 ∧ (f = 0 → y = 0) := by
    rcases hl with rfl | rfl | rfl
    · unfold isF1; rw [ev_dim, h1 2 (by norm_num)]
      by_cases h : f = 2
      · exact ⟨1, by rw [B_true h]; norm_num, by norm_num, le_rfl, by omega⟩
      · exact ⟨0, by rw [B_false h]; norm_num, le_rfl, by norm_num, fun _ => rfl⟩
    · unfold isF2; rw [ev_dim, h1 3 (by norm_num)]
      by_cases h : f = 3
      · exact ⟨1, by rw [B_true h]; norm_num, by norm_num, le_rfl, by omega⟩
      · exact ⟨0, by rw [B_false h]; norm_num, le_rfl, by norm_num, fun _ => rfl⟩
    · unfold isSS0 isSS1; rw [ev_append, ev_dim, ev_dim, h1 15 (by norm_num), h1 16 (by norm_num)]
      by_cases h : f = 15
      · exact ⟨1, by rw [B_true h, B_false (by omega)]; norm_num, by norm_num, le_rfl, by omega⟩
      · by_cases h' : f = 16
        · exact ⟨1, by rw [B_false h, B_true h']; norm_num, by norm_num, le_rfl, by omega⟩
        · exact ⟨0, by rw [B_false h, B_false h']; norm_num, le_rfl, by norm_num, fun _ => rfl⟩
  obtain ⟨y, hy, y0, y1, y2⟩ := eL
  unfold pieceF
  rw [ev_append, ev_append, ev_smul, eP, hy, eV]
  by_cases h : f = 0
  · have := y2 h; subst this
    cases b
    · exact ⟨1, by rw [B_false (by simp), B_true h]; norm_num, by norm_num, le_rfl⟩
    · exact ⟨0, by rw [B_true ⟨h, rfl⟩, B_true h]; norm_num, le_rfl, by norm_num⟩
  · exact ⟨y, by rw [B_false fun x => h x.1, B_false h]; push_cast; ring, y0, y1⟩

/-- the difference of a piece form over a few positions -/
theorem piece_chan {last : Form} (hl : last = isF1 ∨ last = isF2 ∨ last = isSS0 ++ isSS1) (n i j : ℕ) (hi : i < 15) {t : List ℤ} (ht : t = [1, -1, 0, 0] ∨ t = [1, 0, -1, 0] ∨ t = [1, 0, 0, -1]) :
    ∃ z : ℤ, chv σ n ⟨j, smul 128 (pieceF last i), t⟩ = 128 * z ∧ z ≤ 1 := by
  obtain ⟨a, ha, _, a1⟩ := piece01 T hl n i hi
  rcases ht with rfl | rfl | rfl
  · obtain ⟨b, hb, b0, _⟩ := piece01 T hl (n - 1) i hi
    exact ⟨a - b, by simp only [chv, tapAt, ev_smul]; rw [ha, hb]; push_cast; simp; ring, by omega⟩
  · obtain ⟨b, hb, b0, _⟩ := piece01 T hl (n - 2) i hi
    exact ⟨a - b, by simp only [chv, tapAt, ev_smul]; rw [ha, hb]; push_cast; simp; ring, by omega⟩
  · obtain ⟨b, hb, b0, _⟩ := piece01 T hl (n - 3) i hi
    exact ⟨a - b, by simp only [chv, tapAt, ev_smul]; rw [ha, hb]; push_cast; simp; ring, by omega⟩

end

end Chip
