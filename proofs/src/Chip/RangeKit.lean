/-
Chip.RangeKit: values that are 0 or 1, whole numbers with a bound, and the two stages of an adder in these terms.
-/
import Chip.Site

open scoped BigOperators

namespace Chip

/-- value `v` is 0 or 1 -/
def Bit (σ : Val) (v : ℕ) : Prop := σ v = 0 ∨ σ v = 1
/-- value `v` is a whole number from 0 to `m` -/
def UpTo (σ : Val) (m v : ℕ) : Prop := ∃ y : ℕ, y ≤ m ∧ σ v = y
/-- the `n` values from number `a` on are whole numbers, the one with place `i` at most `m i` -/
def Block (σ : Val) (a n : ℕ) (m : ℕ → ℕ) : Prop := ∀ i, i < n → UpTo σ (m i) (a + i)
/-- the `n` values from number `a` on are 0 or 1 -/
def BitBlock (σ : Val) (a n : ℕ) : Prop := ∀ i, i < n → Bit σ (a + i)

section
variable {σ : Val}

theorem B_bit (p : Prop) [Decidable p] : B p = 0 ∨ B p = 1 := by unfold B; split_ifs <;> simp
theorem Bit.of_bool {v : ℕ} (h : Bool01 σ (dim v)) : Bit σ v := by unfold Bool01 at h; rwa [ev_dim] at h
theorem Bit.bool {v : ℕ} (h : Bit σ v) : Bool01 σ (dim v) := by unfold Bool01; rwa [ev_dim]
theorem Bit.of_B {v : ℕ} {p : Prop} [Decidable p] (h : σ v = B p) : Bit σ v := by unfold Bit; rw [h]; exact B_bit p
theorem Bit.zero {v : ℕ} (h : σ v = 0) : Bit σ v := Or.inl h
theorem Bit.up {v : ℕ} (h : Bit σ v) : UpTo σ 1 v := by
  rcases h with h | h
  · exact ⟨0, by norm_num, by rw [h]; simp⟩
  · exact ⟨1, le_rfl, by rw [h]; simp⟩
theorem BitBlock.up {a n : ℕ} (h : BitBlock σ a n) : Block σ a n fun _ => 1 := fun i hi => (h i hi).up
theorem Block.of_bits {f : ℕ → Form} {a n x : ℕ} (h : Bits σ f n x) (hf : ∀ i, f i = dim (a + i)) : BitBlock σ a n := fun i hi => by
  have := h i hi; rw [hf, ev_dim] at this; exact Bit.of_B this
theorem Block.of_bools {f : ℕ → Form} {a n : ℕ} (h : ∀ i, i < n → Bool01 σ (f i)) (hf : ∀ i, f i = dim (a + i)) : BitBlock σ a n := fun i hi => by
  have := h i hi; rw [hf] at this; exact Bit.of_bool this

/-! ### one mode of an adder at most -/

/-- entries of which at most one is open: one of them counts, or none -/
theorem sel_or_idle {hi : ℕ} (l : List (Form × List Form)) (he : ∀ e ∈ l, Entry σ hi e) (h1 : l.Pairwise fun e e' => ¬(All σ e.2 ∧ All σ e'.2)) :
    (∃ s, Sel σ hi s l) ∨ Idle σ hi l := by
  induction l with
  | nil => exact Or.inr (Idle.nil _ _)
  | cons e l ih =>
    obtain ⟨p, q⟩ := List.pairwise_cons.mp h1
    have he0 := he e List.mem_cons_self
    have het : ∀ e ∈ l, Entry σ hi e := fun e' h' => he e' (List.mem_cons_of_mem _ h')
    by_cases hA : All σ e.2
    · left
      obtain ⟨y, hy, _⟩ := he0.1
      exact ⟨y, Sel.head he0 hA hy fun e' h' => ⟨het e' h', fun hA' => p e' h' ⟨hA, hA'⟩⟩⟩
    · rcases ih het q with ⟨s, hs⟩ | hs
      · exact Or.inl ⟨s, Sel.tail he0 hA hs⟩
      · exact Or.inr (Idle.cons he0 hA hs)

/-- the six values of a nibble in the first stage of an adder are 0 or 1 -/
theorem stage1_bits (h0 : σ 0 = 1) {base hi k : ℕ} {forms : ℕ → List (Form × List Form)} (h : Eqns σ (stage1 base forms hi k))
    (hs : (∃ s, Sel σ hi s (forms k)) ∨ Idle σ hi (forms k)) : ∀ i, i < 6 → Bit σ (base + 6 * k + i) := by
  have key : Bit σ (gId base k) ∧ Bit σ (pId base k) ∧ ∀ b, b < 4 → Bit σ (dId base k b) := by
    rcases hs with ⟨s, hs⟩ | hs
    · obtain ⟨a, b, c⟩ := stage1_sel h0 h hs
      exact ⟨Bit.of_B a, Bit.of_B b, fun j hj => Bit.of_B (c j hj)⟩
    · obtain ⟨a, b, c⟩ := stage1_idle h0 h hs
      exact ⟨Or.inl a, Or.inl b, fun j hj => Or.inl (c j hj)⟩
  intro i hi6
  unfold gId pId dId at key
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h2
  · exact key.1
  · exact key.2.1
  · have := key.2.2 (i - 2) (by omega); rwa [show base + 6 * k + 2 + (i - 2) = base + 6 * k + i by omega] at this

theorem stage1_block (h0 : σ 0 = 1) {base hi n : ℕ} {forms : ℕ → List (Form × List Form)} (h : ∀ k, k < n → Eqns σ (stage1 base forms hi k))
    (hs : ∀ k, k < n → (∃ s, Sel σ hi s (forms k)) ∨ Idle σ hi (forms k)) : BitBlock σ base (6 * n) := by
  intro i hi6
  have := stage1_bits h0 (h (i / 6) (by omega)) (hs (i / 6) (by omega)) (i % 6) (Nat.mod_lt _ (by norm_num))
  rwa [show base + 6 * (i / 6) + i % 6 = base + i by omega] at this

/-- without an open mode they are 0 -/
theorem stage1_zero (h0 : σ 0 = 1) {base hi n : ℕ} {forms : ℕ → List (Form × List Form)} (h : ∀ k, k < n → Eqns σ (stage1 base forms hi k))
    (hs : ∀ k, k < n → Idle σ hi (forms k)) : ∀ i, i < 6 * n → σ (base + i) = 0 := by
  intro i hi6
  obtain ⟨a, b, c⟩ := stage1_idle h0 (h (i / 6) (by omega)) (hs (i / 6) (by omega))
  unfold gId at a; unfold pId at b; unfold dId at c
  have e : base + i = base + 6 * (i / 6) + i % 6 := by omega
  have l := Nat.mod_lt i (show 0 < 6 by norm_num)
  rw [e]
  rcases (by omega : i % 6 = 0 ∨ i % 6 = 1 ∨ 2 ≤ i % 6) with h | h | h
  · rw [h]; exact a
  · rw [h]; exact b
  · have := c (i % 6 - 2) (by omega); rwa [show base + 6 * (i / 6) + 2 + (i % 6 - 2) = base + 6 * (i / 6) + i % 6 by omega] at this

/-- all results of an adder, and its carry, are 0 or 1 -/
theorem adder_bits (h0 : σ 0 = 1) {base cout n hi : ℕ} {res : ℕ → ℕ} {forms : ℕ → List (Form × List Form)} (hhi : hi ≤ 30)
    (h1 : ∀ k, k < n → Eqns σ (stage1 base forms hi k)) (h2 : Eqns σ (stage2 base res cout n)) (hs : ∀ k, k < n → (∃ s, Sel σ hi s (forms k)) ∨ Idle σ hi (forms k)) :
    (∀ i, i < 4 * n → Bit σ (res i)) ∧ Bit σ cout := by
  classical
  obtain ⟨a, b⟩ := adder_mixed h0 (s := fun k => if h : ∃ s, Sel σ hi s (forms k) then h.choose else 0) hhi h1 h2 fun k hk => by
    by_cases h : ∃ s, Sel σ hi s (forms k)
    · left; rw [dite_eq_left h]; exact h.choose_spec
    · right; exact ⟨(hs k hk).resolve_left h, dite_eq_right h⟩
  exact ⟨fun i hi => Bit.of_B (a i hi), Bit.of_B b⟩

/-! ### small helpers -/

theorem bool_B {f : Form} (h : Bool01 σ f) : ev σ f = B (ev σ f = 1) := by
  rcases h with h | h
  · rw [B_false (by rw [h]; norm_num), h]
  · rw [B_true h, h]
theorem all_one {f : Form} (h : All σ [f]) : ev σ f = 1 := h _ (List.mem_singleton.2 rfl)
/-- zeros as a block -/
theorem Block.zeros {a n : ℕ} (h : ∀ i, i < n → σ (a + i) = 0) : Block σ a n fun _ => 0 := fun i hi => ⟨0, le_rfl, by rw [h i hi]; simp⟩

end

end Chip
