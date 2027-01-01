/-
Chip.Decode8: decoding.  The code memory delivers one instruction as four bytes.  Byte 0 is the number of the operation and one spare bit; each of the
other three holds a register number in its upper five bits and three spare bits.  The units turn them into one mark for the operation, one mark
for each register, and single bits.
-/
import Chip.Says

open scoped BigOperators

namespace Chip

/-- no two operations have the same code, and every code is below 128 -/
theorem uCode_inj : ∀ u, u < 59 → ∀ v, v < 59 → uCode u = uCode v → u = v := by decide
theorem uCode_lt : ∀ u, u < 59 → uCode u < 128 := by decide

/-- a unit that asks for an operation code, whatever the spare bit above it is -/
theorem evS_uopU {σ : Val} (h0 : σ 0 = 1) {y : ℕ} (hy : ev σ (romB 0) = y) (h : y ≤ 255) {u : ℕ} (hu : u < 59) {lits : List Form} {p : Prop} [Decidable p]
    (hs : Says σ lits p) : evS σ (uopU u lits) = 2 * B (y % 128 = uCode u ∧ p) := by
  have hc := uCode_lt u hu
  have hz : ev σ (romB 0) = ((y : ℤ) : ℚ) := by rw [hy]; push_cast; rfl
  have gate : ∀ c : ℕ, evS σ (tEq (romB 0) (c : ℤ) 0 255 1 lits) = 2 * B (y = c ∧ p) := by
    intro c
    rw [evS_tEq σ h0 _ _ 0 255 1 lits hs.lit _ hz (by positivity) (by exact_mod_cast h)]
    push_cast; rw [one_mul]; congr 1; apply B_congr
    exact and_congr (by exact_mod_cast Iff.rfl) hs.iff
  unfold uopU
  rw [evS_append, gate, gate]
  by_cases hp : p
  · by_cases h1 : y = uCode u
    · have h2 : ¬y = uCode u + 128 := by omega
      have h3 : y % 128 = uCode u := by omega
      simp [B, hp, h1]; omega
    · by_cases h2 : y = uCode u + 128
      · have h3 : y % 128 = uCode u := by omega
        simp [B, hp, h2]; omega
      · have h3 : ¬y % 128 = uCode u := by omega
        simp [B, h1, h2, h3]
  · simp [B, hp]

section
variable {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes8) {y : ℕ → ℕ} (hy : ∀ k, k < 4 → ev σ (romB k) = y k) (h255 : ∀ k, k < 4 → y k ≤ 255)
include h0 E hy h255

/-- the mark of operation `u` says that byte 0 holds its code -/
theorem uop_val : ∀ u, u < 59 → ev σ (uf u) = B (y 0 % 128 = uCode u) := by
  intro u hu
  have m : (⟨uopId u, uopU u [], 0⟩ : Node) ∈ nodes8 := by
    unfold nodes8
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ((mem_cat 59).2 ⟨u, hu, List.mem_singleton.2 rfl⟩))))))
  rw [uf, ev_dim, Says.eqns_get E m, evS_uopU h0 (hy 0 (by norm_num)) (h255 0 (by norm_num)) hu .nil]
  have : B (y 0 % 128 = uCode u ∧ True) = B (y 0 % 128 = uCode u) := B_congr (by simp)
  rw [this]; ring

/-- so exactly one mark is set when byte 0 holds the code of an operation -/
theorem mark_val {u : ℕ} (hu : u < 59) (hc : y 0 % 128 = uCode u) : Mark σ u := by
  intro v hv
  rw [uop_val h0 E hy h255 v hv]
  apply B_congr
  rw [hc]
  exact ⟨fun h => (uCode_inj u hu v hv h).symm, fun h => by rw [h]⟩

/-- the spare bit of byte 0 -/
theorem s0_val : σ s0Id = B ((y 0).testBit 7 = true) := by
  have m : (⟨s0Id, tGe (romB 0) 128 0 255, 0⟩ : Node) ∈ nodes8 := by
    unfold nodes8
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_singleton.2 rfl))))))
  have hz : ev σ (romB 0) = ((y 0 : ℤ) : ℚ) := by rw [hy 0 (by norm_num)]; push_cast; rfl
  have hl := h255 0 (by norm_num)
  rw [Says.eqns_get E m, evS_tGe σ h0 _ 128 0 255 1 [] (by simp) _ hz (by positivity) (by exact_mod_cast hl) (by norm_num)]
  have : B ((128 : ℤ) ≤ (y 0 : ℤ) ∧ All σ []) = B ((y 0).testBit 7 = true) := B_congr (by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨h, _⟩; omega
    · intro h; exact ⟨by omega, all_nil σ⟩)
  rw [this]; push_cast; ring

/-- the single bits of bytes 1 to 3 -/
theorem rb_val : ∀ k, 1 ≤ k → k < 4 → ∀ j, j < 8 → σ (rbId k j) = B ((y k).testBit j = true) := by
  intro k h1 h4 j hj
  have m := (mem_cat 24 (f := fun i => [(⟨rbId (i / 8 + 1) (i % 8), intBit (romB (i / 8 + 1)) 255 (i % 8), 0⟩ : Node)])).2
    ⟨8 * (k - 1) + j, by omega, List.mem_singleton.2 rfl⟩
  rw [show (8 * (k - 1) + j) / 8 + 1 = k by omega, show (8 * (k - 1) + j) % 8 = j by omega] at m
  have m' : (⟨rbId k j, intBit (romB k) 255 j, 0⟩ : Node) ∈ nodes8 := by
    unfold nodes8
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr m))))
  rw [Says.eqns_get E m', evS_intBit σ h0 _ 255 j _ (hy k h4) (h255 k h4)]; ring

omit E in
/-- one mark for each register number in the upper five bits of a byte -/
theorem evS_reg (k : ℕ) (hk : k < 4) (r : ℕ) :
    evS σ (tIn (romB k) (8 * r : ℕ) (8 * r + 8 : ℕ) 0 255) = 2 * B (y k / 8 = r) := by
  have hz : ev σ (romB k) = ((y k : ℤ) : ℚ) := by rw [hy k hk]; push_cast; rfl
  rw [evS_tIn σ h0 _ _ _ 0 255 1 [] (by simp) _ hz (by positivity) (by exact_mod_cast h255 k hk)]
  have : B (((8 * r : ℕ) : ℤ) ≤ (y k : ℤ) ∧ (y k : ℤ) < ((8 * r + 8 : ℕ) : ℤ) ∧ All σ []) = B (y k / 8 = r) := B_congr (by
    constructor
    · rintro ⟨a, b, _⟩; omega
    · intro h; exact ⟨by omega, by omega, all_nil σ⟩)
  rw [this]; push_cast; ring

/-- the register to write, or the register whose content a store writes -/
theorem rd_val : ∀ r, 1 ≤ r → r ≤ 31 → σ (rdId r) = B (y 1 / 8 = r) := by
  intro r h1 h31
  have m := (mem_cat 31 (f := fun i => [(⟨rdId (i + 1), tIn (romB 1) (8 * (i + 1) : ℕ) (8 * (i + 1) + 8 : ℕ) 0 255, 0⟩ : Node)])).2
    ⟨r - 1, by omega, List.mem_singleton.2 rfl⟩
  rw [show r - 1 + 1 = r by omega] at m
  have m' : (⟨rdId r, tIn (romB 1) (8 * r : ℕ) (8 * r + 8 : ℕ) 0 255, 0⟩ : Node) ∈ nodes8 := by
    unfold nodes8
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr m)))
  rw [Says.eqns_get E m', evS_reg h0 hy h255 1 (by norm_num)]; ring

/-- the first register to read -/
theorem rs1_val : ∀ r, 1 ≤ r → r ≤ 31 → σ (rs1Id r) = B (y 2 / 8 = r) := by
  intro r h1 h31
  have m := (mem_cat 31 (f := fun i => [(⟨rs1Id (i + 1), tIn (romB 2) (8 * (i + 1) : ℕ) (8 * (i + 1) + 8 : ℕ) 0 255, 0⟩ : Node)])).2
    ⟨r - 1, by omega, List.mem_singleton.2 rfl⟩
  rw [show r - 1 + 1 = r by omega] at m
  have m' : (⟨rs1Id r, tIn (romB 2) (8 * r : ℕ) (8 * r + 8 : ℕ) 0 255, 0⟩ : Node) ∈ nodes8 := by
    unfold nodes8
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr m))
  rw [Says.eqns_get E m', evS_reg h0 hy h255 2 (by norm_num)]; ring

/-- the second register to read -/
theorem rs2_val : ∀ r, 1 ≤ r → r ≤ 31 → σ (rs2Id r) = B (y 3 / 8 = r) := by
  intro r h1 h31
  have m := (mem_cat 31 (f := fun i => [(⟨rs2Id (i + 1), tIn (romB 3) (8 * (i + 1) : ℕ) (8 * (i + 1) + 8 : ℕ) 0 255, 0⟩ : Node)])).2
    ⟨r - 1, by omega, List.mem_singleton.2 rfl⟩
  rw [show r - 1 + 1 = r by omega] at m
  have m' : (⟨rs2Id r, tIn (romB 3) (8 * r : ℕ) (8 * r + 8 : ℕ) 0 255, 0⟩ : Node) ∈ nodes8 := by
    unfold nodes8
    simp only [List.mem_append]
    exact Or.inl (Or.inr m)
  rw [Says.eqns_get E m', evS_reg h0 hy h255 3 (by norm_num)]; ring

omit E hy h255 in
/-- the return address of a jump: the code memory starts at 2^18, and `W` is the word index plus one -/
theorem ev_linkSrc {W : ℕ} (hW : Bits σ (d1 w1Id) 17 W) (h17 : W < 2 ^ 17) (i : ℕ) (h2 : 2 ≤ i) (h20 : i < 20) :
    ev σ (linkSrc i) = B ((2 ^ 18 + 4 * W).testBit i = true) := by
  have h16 : ev σ (dim (w1Id 16)) = B (W.testBit 16 = true) := hW 16 (by norm_num)
  have t16 : W.testBit 16 = true ↔ W / 2 ^ 16 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
  unfold linkSrc
  by_cases h : i < 18
  · have b : Nat.blt i 18 = true := by rw [Nat.blt_eq]; exact h
    rw [b, Bool.cond_true]
    have := hW (i - 2) (by omega)
    rw [show dim (w1Id (i - 2)) = d1 w1Id (i - 2) from rfl, this]
    apply B_congr
    have m : (2 ^ 18 + 4 * W) % 2 ^ 18 = (2 ^ 2 * W) % 2 ^ 18 := by omega
    have := congrArg (fun x => x.testBit i) m
    simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and, Nat.testBit_two_pow_mul] at this
    rw [this]; simp [h2]
  · have b : Nat.blt i 18 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    rw [b, Bool.cond_false]
    by_cases h18 : i = 18
    · subst h18
      rw [show Nat.beq 18 18 = true from rfl, Bool.cond_true, Says.ev_not h0 h16]
      apply B_congr
      rw [t16, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
    · have h19 : i = 19 := by omega
      subst h19
      rw [show Nat.beq 19 18 = false from rfl, Bool.cond_false, h16]
      apply B_congr
      rw [t16, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega

/-- the link that JAL and JALR write: bits 2 to 19 of the address behind the jump (all other bits are 0), and 0 for every other operation -/
theorem link_val {W : ℕ} (hW : Bits σ (d1 w1Id) 17 W) (h17 : W < 2 ^ 17) : ∀ i, 2 ≤ i → i < 20 →
    σ (linkId i) = B ((y 0 % 128 = uCode uJAL ∨ y 0 % 128 = uCode uJALR) ∧ (2 ^ 18 + 4 * W).testBit i = true) := by
  intro i h2 h20
  have m := (mem_cat 18 (f := fun i => [(⟨linkId (i + 2), uopU uJAL [linkSrc (i + 2)] ++ uopU uJALR [linkSrc (i + 2)], 0⟩ : Node)])).2
    ⟨i - 2, by omega, List.mem_singleton.2 rfl⟩
  rw [show i - 2 + 2 = i by omega] at m
  have m' : (⟨linkId i, uopU uJAL [linkSrc i] ++ uopU uJALR [linkSrc i], 0⟩ : Node) ∈ nodes8 := by
    unfold nodes8
    simp only [List.mem_append]
    exact Or.inr m
  have l := ev_linkSrc h0 hW h17 i h2 h20
  have ne : ¬(uCode uJAL = uCode uJALR) := by decide
  rw [Says.eqns_get E m', evS_append, evS_uopU h0 (hy 0 (by norm_num)) (h255 0 (by norm_num)) (by decide) (.one l),
    evS_uopU h0 (hy 0 (by norm_num)) (h255 0 (by norm_num)) (by decide) (.one l)]
  by_cases a : y 0 % 128 = uCode uJAL
  · have b : ¬y 0 % 128 = uCode uJALR := by rw [a]; exact ne
    simp [B, ite_div, a, ne]
  · by_cases b : y 0 % 128 = uCode uJALR
    · simp [B, ite_div, b, Ne.symm ne]
    · simp [B, a, b]

/-- the same when byte 0 holds the code of operation `u` -/
theorem link_mark {u W : ℕ} (hu : u < 59) (hc : y 0 % 128 = uCode u) (hW : Bits σ (d1 w1Id) 17 W) (h17 : W < 2 ^ 17) : ∀ i, 2 ≤ i → i < 20 →
    σ (linkId i) = B ((u = uJAL ∨ u = uJALR) ∧ (2 ^ 18 + 4 * W).testBit i = true) := by
  intro i h2 h20
  rw [link_val h0 E hy h255 hW h17 i h2 h20, hc]
  apply B_congr
  have a : uCode u = uCode uJAL ↔ u = uJAL := ⟨fun h => uCode_inj u hu _ (by decide) h, fun h => by rw [h]⟩
  have b : uCode u = uCode uJALR ↔ u = uJALR := ⟨fun h => uCode_inj u hu _ (by decide) h, fun h => by rw [h]⟩
  rw [a, b]

end

end Chip
