/-
Chip.DigitOps: the units of the digit operations at an instruction that is none of them.  Their values stand beside the ones that the instruction
uses, so they must be 0 or 1 all the same; the results of the digit operations themselves are 0.
-/
import Chip.Counters
import Chip.Fields
import Chip.Loads
import Chip.Choice
import Chip.Mul

open scoped BigOperators

namespace Chip

variable {σ : Val} {u : ℕ}

/-- the gate of an unselected entry of a bit function is shut -/
theorem evS_fnBit0 (h0 : σ 0 = 1) {z : Form} {hi : ℕ} {g : ℕ → ℕ} {b : ℕ} {lits : List Form} {p : Prop} [Decidable p] (hs : Says σ lits p) (hp : ¬p) {y : ℕ}
    (hy : ev σ z = y) (hl : y ≤ hi) : evS σ (fnBit z hi g b lits) = 0 := by
  unfold fnBit
  rw [evS_append, evS_flips σ h0 z hi g b lits hs.lit y hy hl, B_false fun h => hp (hs.iff.mp h)]
  cases Nat.beq (g 0 / 2 ^ b % 2) 1
  · rw [Bool.cond_false]; simp
  · rw [Bool.cond_true, Says.gate h0 hs, B_false hp]; ring

/-- forms that are 0 or 1 spell a number of that many bits -/
theorem ev_fromBits_bool (f : ℕ → Form) (n lo : ℕ) (h : ∀ i, i < n → Bool01 σ (f (lo + i))) : ∃ a : ℕ, a < 2 ^ n ∧ ev σ (fromBits (row f lo n)) = a := by
  induction n generalizing lo with
  | zero => exact ⟨0, by norm_num, by simp [row, fromBits]⟩
  | succ n ih =>
    obtain ⟨a, ha, e⟩ := ih (lo + 1) fun i hi => by have := h (i + 1) (by omega); rwa [show lo + (i + 1) = lo + 1 + i by ring] at this
    have h1 := h 0 (by omega)
    rw [add_zero] at h1
    rw [row, fromBits, ev_append, ev_smul, e]
    rcases h1 with h1 | h1 <;> rw [h1]
    · exact ⟨2 * a, by rw [pow_succ]; omega, by push_cast; ring⟩
    · exact ⟨2 * a + 1, by rw [pow_succ]; omega, by push_cast; ring⟩

section
variable (h0 : σ 0 = 1) (hm : Mark σ u) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h16 : Eqns σ nodes16) (h18 : Eqns σ nodes18) {b : ℕ}
  (hB : Bits σ Bf 32 b)

/-! ### comparing the place in the record with the number of rows -/

include h0 h10 hB in
theorem rows_bool {j : ℕ} (hj : ∀ m, m < 66 → σ (jtId m) = B (m < j)) : Bool01 σ (dim ltnId) ∧ Bool01 σ (dim eqnId) := by
  obtain ⟨J, hJ, eJ⟩ : ∃ J : ℕ, J ≤ 66 ∧ ev σ jInt = J := ⟨min j 66, by omega, ev_marks jtId j 66 hj⟩
  obtain ⟨n, hn, eN⟩ : ∃ n : ℕ, n ≤ 63 ∧ ev σ (fromBits (row Bf 7 6)) = n :=
    ⟨b / 2 ^ 7 % 2 ^ 6, by omega, ev_fromBits_row σ Bf b 6 7 fun i hi => hB _ (by omega)⟩
  have hz : ev σ (jInt ++ smul (-1) (fromBits (row Bf 7 6))) = (((J : ℤ) - n : ℤ) : ℚ) := by
    rw [ev_append, ev_smul, eJ, eN]; push_cast; ring
  have m1 : (⟨ltnId, tLt (jInt ++ smul (-1) (fromBits (row Bf 7 6))) 0 (-63) 66, 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append, List.mem_cons, true_or, or_true]
  have m2 : (⟨eqnId, tEq (jInt ++ smul (-1) (fromBits (row Bf 7 6))) 0 (-63) 66, 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append, List.mem_cons, true_or, or_true]
  constructor
  · apply bool_of_B (p := (J : ℤ) - n < 0 ∧ All σ [])
    rw [ev_dim, Says.eqns_get h10 m1, evS_tLt σ h0 _ 0 (-63) 66 1 [] (by simp) _ hz (by omega) (by omega) (by norm_num)]
    push_cast; ring
  · apply bool_of_B (p := (J : ℤ) - n = 0 ∧ All σ [])
    rw [ev_dim, Says.eqns_get h10 m2, evS_tEq σ h0 _ 0 (-63) 66 1 [] (by simp) _ hz (by omega) (by omega)]
    push_cast; ring

/-! ### the digits that are read -/

include h0 hm h10 hB in
/-- the mark of the first digit register; the digit-printing operation takes its number from the instruction word -/
theorem seld_val (hu : u ≠ uBPRD) {s : ℕ} (hS : Bits σ spare 10 s) : ∀ r, r < 8 → σ (seldId r) = B (b % 8 = r) := by
  intro r hr
  have m : (⟨seldId r, tAnd (litsOf (row Bf 0 3) r ++ [neg (uf uBPRD)]) ++ tAnd (litsOf (row spare 7 3) r ++ [uf uBPRD]), 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 8).2 ⟨r, hr, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  have p := Says.mark_at hm uBPRD (by decide)
  rw [Says.eqns_get h10 m, evS_append, Says.gate h0 (.append (.spell h0 hB 0 3 r (by norm_num) hr) (.one (Says.ev_not h0 p))),
    Says.gate h0 (.append (.spell h0 hS 7 3 r (by norm_num) hr) (.one p)), B_false (p := s / 2 ^ 7 % 2 ^ 3 = r ∧ u = uBPRD) fun h => hu h.2]
  have : B (b / 2 ^ 0 % 2 ^ 3 = r ∧ ¬u = uBPRD) = B (b % 8 = r) := B_congr (by
    rw [show b / 2 ^ 0 % 2 ^ 3 = b % 8 by omega]; exact ⟨fun h => h.1, fun h => ⟨h, hu⟩⟩)
  rw [this]; push_cast; ring

include h0 h10 hB in
/-- the mark of the second digit register -/
theorem sels_val : ∀ r, r < 8 → σ (selsId r) = B (b / 8 % 8 = r) := by
  intro r hr
  have m : (⟨selsId r, tAnd (litsOf (row Bf 3 3) r), 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 8).2 ⟨r, hr, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  rw [Says.eqns_get h10 m, Says.gate h0 (.spell h0 hB 3 3 r (by norm_num) hr)]
  have : B (b / 2 ^ 3 % 2 ^ 3 = r) = B (b / 8 % 8 = r) := B_congr (by rw [show b / 2 ^ 3 % 2 ^ 3 = b / 8 % 8 by omega])
  rw [this]; push_cast; ring

include h0 in
/-- of eight registers the marked one passes its digit on -/
theorem digit_read {sel : ℕ → ℕ} {f : ℕ → Form} {s : ℕ} (hs : s < 8) (h1 : ∀ r, r < 8 → σ (sel r) = B (s = r)) (h2 : ∀ r, r < 8 → Bool01 σ (f r)) :
    evS σ (cat 8 fun r => tAnd [dim (sel r), f r]) = 2 * B (ev σ (f s) = 1) := by
  rw [evS_cat]
  refine sum_pick' hs fun r hr => ?_
  have e2 : ev σ (f r) = B (ev σ (f r) = 1) := by rcases h2 r hr with h | h <;> rw [h] <;> simp [B]
  rw [Says.gate h0 (.cons (show ev σ (dim (sel r)) = B (s = r) by rw [ev_dim]; exact h1 r hr) (.one e2))]
  push_cast; rw [one_mul]; congr 1; exact B_congr and_comm
where
  sum_pick' {s : ℕ} (hs : s < 8) {g : ℕ → ℚ} (hg : ∀ r, r < 8 → g r = 2 * B (ev σ (f r) = 1 ∧ s = r)) :
      ∑ r ∈ Finset.range 8, g r = 2 * B (ev σ (f s) = 1) := Says.sum_pick 8 s hs (fun r => ev σ (f r) = 1) g hg

include h0 hm h10 h12 hB in
/-- the digit of the first register is a bit pattern -/
theorem ddig_bool (hu : u ≠ uBPRD) {s : ℕ} (hS : Bits σ spare 10 s) (hd : ∀ r i, r < 8 → i < 4 → Bool01 σ (digF 2 r i)) :
    ∀ i, i < 4 → Bool01 σ (dim (ddigId i)) := by
  intro i hi
  have m : (⟨ddigId i, cat 8 fun r => tAnd [dim (seldId r), digF 2 r i], 0⟩ : Node) ∈ nodes12 := by
    unfold nodes12; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 4).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  apply bool_of_B (p := ev σ (digF 2 (b % 8) i) = 1)
  rw [ev_dim, Says.eqns_get h12 m, digit_read h0 (Nat.mod_lt _ (by norm_num)) (seld_val h0 hm h10 hB hu hS) fun r hr => hd r i hr hi]; ring

include h0 h10 h12 hB in
/-- … and so is the digit of the second register -/
theorem sdig_bool (hd : ∀ r i, r < 8 → i < 4 → Bool01 σ (digF 1 r i)) : ∀ i, i < 4 → Bool01 σ (dim (sdigId i)) := by
  intro i hi
  have m : (⟨sdigId i, cat 8 fun r => tAnd [dim (selsId r), digF 1 r i], 0⟩ : Node) ∈ nodes12 := by
    unfold nodes12; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 4).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  apply bool_of_B (p := ev σ (digF 1 (b / 8 % 8) i) = 1)
  rw [ev_dim, Says.eqns_get h12 m, digit_read h0 (Nat.mod_lt _ (by norm_num)) (sels_val h0 h10 hB) fun r hr => hd r i hr hi]; ring

include h0 h10 hB in
/-- the multiplier of the digit operations is at most 9 -/
theorem mcl_val : ∀ i, i < 4 → σ (mclId i) = B ((min (b / 2 ^ 20 % 16) 9).testBit i = true) := by
  intro i hi
  have m : (⟨mclId i, flips (fromBits (row Bf 20 4)) 0 15 (fun v => min v 9) 15 i [], 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 4).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  have e : ev σ (fromBits (row Bf 20 4)) = ((b / 2 ^ 20 % 16 : ℕ) : ℚ) := ev_fromBits_row σ Bf b 4 20 fun i hi => hB _ (by omega)
  rw [Says.eqns_get h10 m]
  have := evS_flips σ h0 (fromBits (row Bf 20 4)) 15 (fun v => min v 9) i [] (by simp) _ e (by omega)
  rw [show ((15 : ℕ) : ℤ) = 15 from rfl] at this
  rw [this, B_true (all_nil σ), Nat.testBit_eq_decide_div_mod_eq]
  simp only [Nat.zero_min, Nat.zero_div, Nat.zero_mod]
  rcases Nat.mod_two_eq_zero_or_one (min (b / 2 ^ 20 % 16) 9 / 2 ^ i) with h | h <;> rw [h] <;> simp [B]

/-! ### results of the digit operations -/

include h0 h10 h12 hB in
/-- the product of a digit and the multiplier is a small number -/
theorem bprod_val (h14 : Eqns σ nodes14) (hd : ∀ r i, r < 8 → i < 4 → Bool01 σ (digF 1 r i)) : ∃ y : ℕ, y ≤ 135 ∧ σ bprodId = y := by
  have m : (⟨bprodId, catFrom (fun v => tAnd (litsOf (row (d1 sdigId) 0 4) v) v (fromBits (row (d1 mclId) 0 4))) 1 15, 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; simp only [List.mem_append, List.mem_singleton, true_or]
  obtain ⟨sd, h16, hS⟩ := exists_bits σ (d1 sdigId) 4 fun i hi => sdig_bool h0 h10 h12 hB hd i hi
  have hM : Bits σ (d1 mclId) 4 (min (b / 2 ^ 20 % 16) 9) := fun i hi => by rw [d1, ev_dim]; exact mcl_val h0 h10 hB i hi
  have eM : ev σ (fromBits (row (d1 mclId) 0 4)) = ((min (b / 2 ^ 20 % 16) 9 : ℕ) : ℚ) := by
    rw [ev_fromBits_row σ (d1 mclId) (min (b / 2 ^ 20 % 16) 9) 4 0 fun i hi => hM _ (by omega)]
    rw [show min (b / 2 ^ 20 % 16) 9 / 2 ^ 0 % 2 ^ 4 = min (b / 2 ^ 20 % 16) 9 by omega]
  refine ⟨sd * min (b / 2 ^ 20 % 16) 9, ?_, ?_⟩
  · have : sd ≤ 15 := by omega
    have : min (b / 2 ^ 20 % 16) 9 ≤ 9 := by omega
    calc sd * min (b / 2 ^ 20 % 16) 9 ≤ 15 * 9 := Nat.mul_le_mul (by omega) this
      _ = 135 := by norm_num
  · rw [Says.eqns_get h14 m, evS_catFrom]
    have term : ∀ i ∈ Finset.range 15, evS σ (tAnd (litsOf (row (d1 sdigId) 0 4) (1 + i)) ((1 + i : ℕ) : ℤ) (fromBits (row (d1 mclId) 0 4))) =
        2 * ((min (b / 2 ^ 20 % 16) 9 : ℕ) : ℚ) * (((1 + i : ℕ) : ℚ) * B (sd = 1 + i)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have s1 := Says.spell h0 hS 0 4 (1 + i) (by norm_num) (by omega)
      rw [evS_tAnd σ h0 _ _ _ s1.lit, eM, B_congr s1.iff, show sd / 2 ^ 0 % 2 ^ 4 = sd by omega]; push_cast; ring
    rw [Finset.sum_congr rfl term, ← Finset.mul_sum, sum_pick15 sd h16]; push_cast; ring

include h0 hm h10 h12 h16 h18 hB in
/-- the digit and the carry that a digit operation writes are 0 at every other instruction -/
theorem bd_idle (h14 : Eqns σ nodes14) (hu : u ∉ [uBMAC, uBMSB, uBLD, uBPRD]) {s e m : ℕ} (hS : Bits σ spare 10 s) (hE : Bits σ EA 32 e)
    (hM : Bits σ mem 32 m) {R : Prop} [Decidable R] (hR : σ inRamId = B R) (hd : ∀ p r i, 1 ≤ p → p ≤ 2 → r < 8 → i < 4 → Bool01 σ (digF p r i))
    (hc : ∀ i, 4 ≤ i → i < 8 → Bool01 σ (pBD i)) : ∀ i, i < 4 → σ (bdDigId i) = 0 ∧ σ (bdCarId i) = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
  obtain ⟨u1, u2, u3, u4⟩ := hu
  obtain ⟨dv, d1', eD⟩ := ev_fromBits_bool (σ := σ) (d1 ddigId) 4 0 fun i hi => by
    rw [Nat.zero_add]; exact ddig_bool h0 hm h10 h12 hB u4 hS (fun r i hr hi => hd 2 r i (by norm_num) le_rfl hr hi) i hi
  obtain ⟨pv, p1, eP⟩ := bprod_val h0 h10 h12 hB h14 fun r i hr hi => hd 1 r i le_rfl (by norm_num) hr hi
  obtain ⟨cin, c1, eC⟩ := ev_fromBits_bool (σ := σ) pBD 4 4 fun i hi => hc _ (by omega) (by omega)
  have nib : ∀ i, i < 4 → σ (bnibId i) = 0 := by
    intro i hi
    have mm : (⟨bnibId i, cat 4 fun k => tAnd ([uf uBLD, mem (8 * k + i), dim inRamId] ++ lane k), 0⟩ : Node) ∈ nodes16 := by
      unfold nodes16; simp only [List.mem_append]
      repeat (first | exact Or.inr ((mem_cat 4).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
    rw [Says.eqns_get h16 mm, evS_cat, Finset.sum_eq_zero, zero_div]
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [Says.gate h0 (.append (.cons (Says.mark_at hm uBLD (by decide)) (.cons (hM (8 * k + i) (by omega))
      (.one (show ev σ (dim inRamId) = B R by rw [ev_dim, hR])))) (says_lane h0 hE k hk')), B_false fun h => u3 h.1.1]
    ring
  obtain ⟨nb, n1, eN⟩ := ev_fromBits_bool (σ := σ) (d1 bnibId) 4 0 fun i hi => Or.inl (by rw [Nat.zero_add, d1, ev_dim]; exact nib i hi)
  have b6 := hB 6 (by norm_num)
  have s1 := Says.cons (Says.mark_at hm uBMAC (by decide)) (.one (Says.ev_not h0 b6))
  have s2 := Says.cons (Says.mark_at hm uBMAC (by decide)) (.one b6)
  have s3 := Says.one (Says.mark_at hm uBMSB (by decide))
  have s4 := Says.one (Says.mark_at hm uBLD (by decide))
  have z1 : ev σ (fromBits (row (d1 ddigId) 0 4) ++ dim bprodId ++ fromBits (row pBD 4 4)) = ((dv + pv + cin : ℕ) : ℚ) := by
    rw [ev_append, ev_append, ev_dim, eD, eP, eC]; push_cast; ring
  have z2 : ev σ (dim bprodId ++ fromBits (row pBD 4 4)) = ((pv + cin : ℕ) : ℚ) := by rw [ev_append, ev_dim, eP, eC]; push_cast; ring
  have z3 : ev σ (cst 150 ++ fromBits (row (d1 ddigId) 0 4) ++ smul (-1) (dim bprodId) ++ smul (-1) (fromBits (row pBD 4 4))) =
      ((150 + dv - pv - cin : ℕ) : ℚ) := by
    rw [ev_append, ev_append, ev_append, ev_smul, ev_smul, ev_dim, ev_cst σ h0, eD, eP, eC, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have all : ∀ (g : ℕ → ℕ) (g' : ℕ → ℕ) (g3 : ℕ → ℕ) (g4 : ℕ → ℕ) (i : ℕ),
      evS σ (fnBit (fromBits (row (d1 ddigId) 0 4) ++ dim bprodId ++ fromBits (row pBD 4 4)) 165 g i [uf uBMAC, neg (Bf 6)] ++
        (fnBit (dim bprodId ++ fromBits (row pBD 4 4)) 150 g' i [uf uBMAC, Bf 6] ++
        (fnBit (cst 150 ++ fromBits (row (d1 ddigId) 0 4) ++ smul (-1) (dim bprodId) ++ smul (-1) (fromBits (row pBD 4 4))) 165 g3 i [uf uBMSB] ++
        (fnBit (fromBits (row (d1 bnibId) 0 4)) 15 g4 i [uf uBLD] ++ [])))) = 0 := by
    intro g g' g3 g4 i
    rw [evS_append, evS_append, evS_append, evS_append, evS_fnBit0 h0 s1 (fun h => u1 h.1) z1 (by omega), evS_fnBit0 h0 s2 (fun h => u1 h.1) z2 (by omega),
      evS_fnBit0 h0 s3 u2 z3 (by omega), evS_fnBit0 h0 s4 u3 eN (by omega), evS_nil]
    ring
  intro i hi
  have m1 : (⟨bdDigId i, bnDig i, 0⟩ : Node) ∈ nodes18 := by
    unfold nodes18; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 4).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  have m2 : (⟨bdCarId i, bnCar i, 0⟩ : Node) ∈ nodes18 := by
    unfold nodes18; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 4).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  constructor
  · have z : evS σ (bnDig i) = 0 := all (fun v => v % 10) (fun v => v % 10) (fun v => v % 10) (fun v => min v 9) i
    rw [Says.eqns_get h18 m1, z, zero_div]
  · have z : evS σ (bnCar i) = 0 := all (fun v => v / 10) (fun v => v / 10) (fun v => 15 - v / 10) (fun _ => 0) i
    rw [Says.eqns_get h18 m2, z, zero_div]

include h0 hm h16 in
/-- the mark "this character is a digit" is 0 at every instruction that does not ask for it -/
theorem isdig_idle (hu : u ≠ uBSCAN) {e m : ℕ} (hE : Bits σ EA 32 e) (hM : Bits σ mem 32 m) : σ isdigId = 0 := by
  have mm : (⟨isdigId, cat 4 fun k => tAnd ([uf uBSCAN] ++ lane k ++ litsOf (row mem (8 * k + 3) 5) 6) ++
      tAnd ([uf uBSCAN] ++ lane k ++ litsOf (row mem (8 * k + 1) 7) 28), 0⟩ : Node) ∈ nodes16 := by
    unfold nodes16; simp only [List.mem_append]
    repeat (first | exact Or.inr (List.mem_singleton.2 rfl) | apply Or.inl)
  rw [Says.eqns_get h16 mm, evS_cat, Finset.sum_eq_zero, zero_div]
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have p := Says.one (Says.mark_at hm uBSCAN (by decide))
  rw [evS_append, Says.gate h0 (.append (.append p (says_lane h0 hE k hk')) (.spell h0 hM (8 * k + 3) 5 6 (by omega) (by norm_num))),
    Says.gate h0 (.append (.append p (says_lane h0 hE k hk')) (.spell h0 hM (8 * k + 1) 7 28 (by omega) (by norm_num))),
    B_false fun h => hu h.1.1, B_false fun h => hu h.1.1]
  ring

end

end Chip
