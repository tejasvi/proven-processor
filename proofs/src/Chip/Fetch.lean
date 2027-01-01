/-
Chip.Fetch: the word index of the instruction.  It is the target of the last jump plus the number of instructions finished since, modulo 2^16;
beside it stand the index plus one (for the link of a jump), the place in the record as a number and the number of quotient digits so far.
-/
import Chip.Counters

open scoped BigOperators

namespace Chip

/-! ### adding one to a number, bit by bit -/

/-- a run of bits that are all 1 -/
theorem Says.ones {σ : Val} {f : ℕ → Form} {m a : ℕ} (h : Bits σ f m a) (lo n : ℕ) (hm : lo + n ≤ m) :
    Says σ (row f lo n) (a / 2 ^ lo % 2 ^ n = 2 ^ n - 1) := by
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (mem_row n lo).mp hx
    exact h.lit (by omega)
  · rw [all_row]
    constructor
    · intro hh
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < n
      · have := hh i hi
        rw [h _ (by omega), B_eq_one, Nat.add_comm lo i] at this
        simp [this]
      · simp [hi]
    · intro hh i hi
      have := congrArg (fun x => x.testBit i) hh
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and] at this
      rw [h _ (by omega), Nat.add_comm lo i, B_eq_one]; exact this

/-- adding one flips a bit exactly when all lower bits are 1 -/
theorem Says.testBit_add_one (x k : ℕ) : (x + 1).testBit k = (x.testBit k ^^ decide (x % 2 ^ k = 2 ^ k - 1)) := by
  have hp : 0 < 2 ^ k := by positivity
  have hd : 2 ^ k ∣ x + 1 ↔ x % 2 ^ k = 2 ^ k - 1 := by
    have hl := Nat.mod_lt x hp
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    constructor
    · intro h
      by_contra hne
      by_cases h1 : 2 ^ k = 1
      · omega
      · rw [Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    · intro h
      by_cases h1 : 2 ^ k = 1
      · rw [h1]; exact Nat.mod_one _
      · rw [Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega), h, Nat.sub_add_cancel hp, Nat.mod_self]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.succ_div]
  by_cases h : 2 ^ k ∣ x + 1
  · rw [ite_eq_left h]
    simp only [hd.mp h, decide_true, Bool.xor_true]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with g | g <;> simp [g, Nat.add_mod]
  · rw [ite_eq_right h]
    have : ¬x % 2 ^ k = 2 ^ k - 1 := fun hh => h (hd.mpr hh)
    simp [this]

/-! ### the word index -/

/-- the low six bits of the last jump's target plus the count, plus `extra` -/
def lowSum (extra : ℕ) : Form := fromBits (row anchorF 0 6) ++ nInt ++ cst extra

section
variable {σ : Val} (h0 : σ 0 = 1) {an n : ℕ} (ha : Bits σ anchorF 16 an) (h16 : an < 2 ^ 16) (hn : ev σ nInt = n) (h63 : n ≤ 63)
include h0 ha hn

theorem ev_lowSum (extra : ℕ) : ev σ (lowSum extra) = ((an % 64 + n + extra : ℕ) : ℚ) := by
  unfold lowSum
  rw [ev_append, ev_append, ev_fromBits_row σ anchorF an 6 0 (fun i hi => ha _ (by omega)), hn, ev_cst σ h0]
  push_cast; simp

include h16 h63

/-- bit `j` of the sum of the last jump's target, the count and `extra` -/
theorem evS_addSmall (extra : ℕ) (hx : extra ≤ 1) (j : ℕ) (hj : j < 17) :
    evS σ (addSmall extra j) = 2 * B ((an + n + extra).testBit j = true) := by
  have hL := ev_lowSum h0 ha hn extra
  have hl : an % 64 + n + extra ≤ 126 + extra := by omega
  have hZ : ev σ (lowSum extra) = (((an % 64 + n + extra : ℕ) : ℤ) : ℚ) := by rw [hL]; push_cast; rfl
  have hdiv : (an + n + extra) / 64 = an / 64 + (an % 64 + n + extra) / 64 := by omega
  -- the gate of the carry
  have carry : ∀ (c : ℤ) (lits : List Form) (p : Prop) [Decidable p], Says σ lits p →
      evS σ (tGe (lowSum extra) 64 0 ((126 + extra : ℕ) : ℤ) c lits) = 2 * (c * B (64 ≤ an % 64 + n + extra ∧ p)) := by
    intro c lits p _ hs
    rw [evS_tGe σ h0 (lowSum extra) 64 0 _ c lits hs.lit _ hZ (by positivity) (by exact_mod_cast hl) (by norm_num)]
    congr 2; apply B_congr
    constructor
    · rintro ⟨x, y⟩; exact ⟨by exact_mod_cast x, hs.iff.mp y⟩
    · rintro ⟨x, y⟩; exact ⟨by exact_mod_cast x, hs.iff.mpr y⟩
  by_cases h6 : j < 6
  · have e : addSmall extra j = intBit (lowSum extra) (126 + extra) j := by
      have : Nat.blt j 6 = true := by rw [Nat.blt_eq]; exact h6
      unfold addSmall; simp only [this, Bool.cond_true]; rfl
    rw [e, evS_intBit σ h0 _ _ j _ hL hl]
    congr 1; apply B_congr
    have m : (an + n + extra) % 2 ^ 6 = (an % 64 + n + extra) % 2 ^ 6 := by omega
    have := congrArg (fun x => x.testBit j) m
    simp only [Nat.testBit_mod_two_pow, h6, decide_true, Bool.true_and] at this
    rw [this]
  · have b6 : Nat.blt j 6 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h6
    -- bit j of the sum is bit j - 6 of the quotient by 64
    have hq : (an + n + extra).testBit j = (an / 64 + (an % 64 + n + extra) / 64).testBit (j - 6) := by
      rw [← hdiv, show (64 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_div_two_pow, show j - 6 + 6 = j by omega]
    have hc : (an % 64 + n + extra) / 64 = if 64 ≤ an % 64 + n + extra then 1 else 0 := by split_ifs <;> omega
    have hbelow := Says.ones ha 6 (j - 6) (by omega)
    have haj : an.testBit j = (an / 64).testBit (j - 6) := by
      rw [show (64 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_div_two_pow, show j - 6 + 6 = j by omega]
    by_cases h15 : j < 16
    · have b16 : Nat.blt j 16 = true := by rw [Nat.blt_eq]; exact h15
      have e : addSmall extra j = tAnd [anchorF j] ++ tGe (lowSum extra) 64 0 ((126 + extra : ℕ) : ℤ) 1 (row anchorF 6 (j - 6) ++ [neg (anchorF j)]) ++
          tGe (lowSum extra) 64 0 ((126 + extra : ℕ) : ℤ) (-1) (row anchorF 6 (j - 6) ++ [anchorF j]) := by
        unfold addSmall; simp only [b6, b16, Bool.cond_false, Bool.cond_true]; rfl
      rw [e, evS_append, evS_append, Says.gate h0 (.one (ha j h15)), carry _ _ _ (.append hbelow (.one (Says.ev_not h0 (ha j h15)))),
        carry _ _ _ (.append hbelow (.one (ha j h15))), hq, hc, haj]
      rw [show (2 : ℕ) ^ 6 = 64 from rfl]
      by_cases c1 : 64 ≤ an % 64 + n + extra
      · simp only [c1, ite_true, true_and, Says.testBit_add_one]
        by_cases c2 : an / 64 % 2 ^ (j - 6) = 2 ^ (j - 6) - 1 <;> cases (an / 64).testBit (j - 6) <;> simp [B, c2]
      · simp only [c1, ite_false, false_and, Nat.add_zero, B_false not_false]
        push_cast; ring
    · have j16 : j = 16 := by omega
      subst j16
      have e : addSmall extra 16 = tGe (lowSum extra) 64 0 ((126 + extra : ℕ) : ℤ) 1 (row anchorF 6 10) := rfl
      have hbig : an / 64 < 2 ^ 10 := by omega
      rw [e, carry _ _ _ hbelow, hq, hc]
      rw [show (2 : ℕ) ^ 6 = 64 from rfl, show 16 - 6 = 10 from rfl]
      have z : (an / 64).testBit 10 = false := Nat.testBit_lt_two_pow hbig
      by_cases c1 : 64 ≤ an % 64 + n + extra
      · simp only [c1, ite_true, true_and, Says.testBit_add_one, z]
        push_cast; rw [one_mul]; congr 1; apply B_congr; simp
      · simp only [c1, ite_false, false_and, Nat.add_zero, z]
        simp [B]

/-- the word index of the instruction -/
theorem w_bits (E : Eqns σ nodes4) : Bits σ (d1 wId) 16 ((an + n) % 2 ^ 16) := by
  intro j hj
  have m : (⟨wId j, addSmall 0 j, 0⟩ : Node) ∈ nodes4 := by
    unfold nodes4
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr ((mem_cat 16).2 ⟨j, hj, List.mem_singleton.2 rfl⟩))))
  rw [d1, ev_dim, Says.eqns_get E m, evS_addSmall h0 ha h16 hn h63 0 (by norm_num) j (by omega), Nat.testBit_mod_two_pow, Nat.add_zero]
  simp [hj]

/-- the word index plus one, with its carry -/
theorem w1_bits (E : Eqns σ nodes4) : Bits σ (d1 w1Id) 17 (an + n + 1) := by
  intro j hj
  have m : (⟨w1Id j, addSmall 1 j, 0⟩ : Node) ∈ nodes4 := by
    unfold nodes4
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr ((mem_cat 17).2 ⟨j, hj, List.mem_singleton.2 rfl⟩)))
  rw [d1, ev_dim, Says.eqns_get E m, evS_addSmall h0 ha h16 hn h63 1 (by norm_num) j hj]; ring

end

/-! ### places in the record as numbers -/

section
variable {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes4) {j : ℕ} (hj : ev σ jInt = j) (h66 : j ≤ 66)
include h0 E hj h66

/-- the place in the record as a binary number -/
theorem jbin_bits : Bits σ (d1 jbinId) 7 j := by
  intro i hi
  have m : (⟨jbinId i, intBit jInt 66 i, 0⟩ : Node) ∈ nodes4 := by
    unfold nodes4
    exact List.mem_append_right _ ((mem_cat 7).2 ⟨i, hi, List.mem_singleton.2 rfl⟩)
  rw [d1, ev_dim, Says.eqns_get E m, evS_intBit σ h0 _ 66 i j hj h66]; ring

/-- the number of quotient digits so far: tokens since the start of the record, less one, less the tokens since the last digit -/
theorem nd_val {v : ℕ} (hv : ev σ vInt = v) (h3 : v ≤ 3) : ∀ d, 1 ≤ d → d ≤ 8 → σ (ndId d) = B (j = v + 1 + d) := by
  intro d h1 h8
  have m : (⟨ndId (d - 1 + 1), tEq (jInt ++ cst (-1) ++ smul (-1) vInt) ((d - 1 + 1 : ℕ) : ℤ) (-4) 66, 0⟩ : Node) ∈ nodes4 := by
    unfold nodes4
    simp only [List.mem_append]
    exact Or.inl (Or.inr ((mem_cat 8).2 ⟨d - 1, by omega, List.mem_singleton.2 rfl⟩))
  have hz : ev σ (jInt ++ cst (-1) ++ smul (-1) vInt) = (((j : ℤ) - 1 - v : ℤ) : ℚ) := by
    rw [ev_append, ev_append, ev_cst σ h0, ev_smul, hj, hv]; push_cast; ring
  rw [show d - 1 + 1 = d by omega] at m
  rw [Says.eqns_get E m, evS_tEq σ h0 _ _ (-4) 66 1 [] (by simp) _ hz (by omega) (by omega)]
  have : B ((j : ℤ) - 1 - v = (d : ℤ) ∧ All σ []) = B (j = v + 1 + d) := B_congr ⟨fun h => by omega, fun h => ⟨by omega, all_nil σ⟩⟩
  rw [this]; push_cast; ring

end

/-- text tokens caught since the start of a call -/
theorem capt_val {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes4) {n : ℕ} (h : Count σ xcap isTCO n) : ∀ m, m < 80 → σ (captId m) = B (m < n) := by
  intro m hm
  have : (⟨captId m, thermo xcap isTCO m, 0⟩ : Node) ∈ nodes4 := by
    unfold nodes4
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl ((mem_cat 80).2 ⟨m, hm, List.mem_singleton.2 rfl⟩))))
  rw [Says.eqns_get E this, evS_thermo h0 h]; ring

end Chip
