/-
Chip.Loads: the paths of loads and stores, the address tests, the fault marks and the branch decision.  Every statement holds for all 2^32
addresses, all memory words and all register contents.
-/
import Chip.Says

open scoped BigOperators

namespace Chip

/-! ### parts of a word -/

/-- the `n` bits of `m` from bit `lo` on -/
def field (m lo n : ℕ) : ℕ := m / 2 ^ lo % 2 ^ n
/-- an `n`-bit number extended to 32 bits with copies of its top bit -/
def sext (n x : ℕ) : ℕ := if x < 2 ^ (n - 1) then x else x + (2 ^ 32 - 2 ^ n)
/-- the number `m` with the `n` bits from bit `lo` on replaced by the lowest `n` bits of `x` -/
def splice (m lo n x : ℕ) : ℕ := m % 2 ^ lo + 2 ^ lo * (x % 2 ^ n) + 2 ^ (lo + n) * (m / 2 ^ (lo + n))

theorem testBit_field (m lo n i : ℕ) : (field m lo n).testBit i = (decide (i < n) && m.testBit (lo + i)) := by
  unfold field
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i lo]

theorem field_lt (m lo n : ℕ) : field m lo n < 2 ^ n := Nat.mod_lt _ (by positivity)

theorem Says.testBit_msb {n x : ℕ} (hn : 0 < n) (hx : x < 2 ^ n) : x.testBit (n - 1) = decide (2 ^ (n - 1) ≤ x) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.mpr
  have e : 2 ^ n = 2 ^ (n - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have hlt : x / 2 ^ (n - 1) < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← e]; exact hx
  constructor
  · intro h
    have : 0 < x / 2 ^ (n - 1) := Nat.pos_of_ne_zero fun h' => by rw [h'] at h; simp at h
    exact (Nat.div_pos_iff.mp this).2
  · intro h
    have : 0 < x / 2 ^ (n - 1) := Nat.div_pos h (by positivity)
    generalize x / 2 ^ (n - 1) = q at *
    omega

/-- the extended number has the bits of the short one, and above them copies of its top bit -/
theorem testBit_sext {n x i : ℕ} (hn : 0 < n) (hn' : n ≤ 32) (hx : x < 2 ^ n) (hi : i < 32) :
    (sext n x).testBit i = x.testBit (min i (n - 1)) := by
  have top := Says.testBit_msb hn hx
  unfold sext
  by_cases h : x < 2 ^ (n - 1)
  · simp only [h, ite_true]
    by_cases hh : i ≤ n - 1
    · rw [Nat.min_eq_left hh]
    · rw [Nat.min_eq_right (by omega), top, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      simp [h]
  · have e : 2 ^ 32 - 2 ^ n = 2 ^ n * (2 ^ (32 - n) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
    simp only [h, ite_false]
    rw [e, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx]
    by_cases hh : i < n
    · rw [ite_eq_left hh, Nat.min_eq_left (by omega)]
    · rw [ite_eq_right hh, Nat.testBit_two_pow_sub_one, Nat.min_eq_right (by omega), top]; simp; omega

theorem sext_lt {n x : ℕ} (hn' : n ≤ 32) (hx : x < 2 ^ n) : sext n x < 2 ^ 32 := by
  have : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hn'
  unfold sext
  split_ifs <;> omega

/-- the extension is the one of the library of bit vectors -/
theorem sext_bitVec {n x : ℕ} (hn : 0 < n) (hn' : n ≤ 32) (hx : x < 2 ^ n) : (BitVec.ofNat n x).signExtend 32 = BitVec.ofNat 32 (sext n x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, testBit_sext hn hn' hx hi, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
  by_cases h : i < n
  · rw [Nat.min_eq_left (by omega)]; simp [h, hi]
  · rw [Nat.min_eq_right (by omega)]; simp [h, hi, hn]

/-- the bits of a number with some bits replaced -/
theorem testBit_splice (m lo n x i : ℕ) :
    (splice m lo n x).testBit i = if i < lo then m.testBit i else if i < lo + n then x.testBit (i - lo) else m.testBit i := by
  have h1 : m % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ (by positivity)
  have h2 : x % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
  have e : splice m lo n x = 2 ^ lo * (2 ^ n * (m / 2 ^ (lo + n)) + x % 2 ^ n) + m % 2 ^ lo := by unfold splice; rw [pow_add]; ring
  rw [e, Nat.testBit_two_pow_mul_add _ h1]
  by_cases h : i < lo
  · rw [ite_eq_left h, ite_eq_left h, Nat.testBit_mod_two_pow]; simp [h]
  · rw [ite_eq_right h, ite_eq_right h, Nat.testBit_two_pow_mul_add _ h2]
    by_cases h' : i < lo + n
    · rw [ite_eq_left (by omega), ite_eq_left h', Nat.testBit_mod_two_pow]; simp; omega
    · rw [ite_eq_right (by omega), ite_eq_right h', Nat.testBit_div_two_pow]; congr 1; omega

theorem splice_lt {m lo n x : ℕ} (hm : m < 2 ^ 32) (h : lo + n ≤ 32) : splice m lo n x < 2 ^ 32 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_splice, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hi))

/-! ### the bytes of the read-only memory -/

theorem dbit_mem {i : ℕ} (hi : i < 32) : (⟨dbitId i, intBit (dromB (i / 8)) 255 (i % 8), 0⟩ : Node) ∈ nodes18 := by
  unfold nodes18
  simp only [List.mem_append]
  repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)

/-- the four bytes that the read-only memory delivers as numbers become bits -/
theorem dbit_byte {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes18) {k y : ℕ} (hk : k < 4) (hy : ev σ (dromB k) = y) (h : y ≤ 255) :
    ∀ j, j < 8 → σ (dbitId (8 * k + j)) = B (y.testBit j = true) := by
  intro j hj
  have e1 : (8 * k + j) / 8 = k := by omega
  have e2 : (8 * k + j) % 8 = j := by omega
  rw [Says.eqns_get E (dbit_mem (by omega)), e1, e2, evS_intBit σ h0 _ 255 j y hy h]; ring

/-- … and together the word they spell, lowest byte first -/
theorem dbit_bits {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes18) (y : ℕ → ℕ) (hy : ∀ k, k < 4 → ev σ (dromB k) = y k) (h : ∀ k, k < 4 → y k ≤ 255) :
    Bits σ (d1 dbitId) 32 (y 0 + 2 ^ 8 * y 1 + 2 ^ 16 * y 2 + 2 ^ 24 * y 3) := by
  intro i hi
  have key : (y 0 + 2 ^ 8 * y 1 + 2 ^ 16 * y 2 + 2 ^ 24 * y 3).testBit i = (y (i / 8)).testBit (i % 8) := by
    have a0 : y 0 < 2 ^ 8 := by have := h 0 (by norm_num); omega
    have a1 : y 1 < 2 ^ 8 := by have := h 1 (by norm_num); omega
    have a2 : y 2 < 2 ^ 8 := by have := h 2 (by norm_num); omega
    rw [show y 0 + 2 ^ 8 * y 1 + 2 ^ 16 * y 2 + 2 ^ 24 * y 3 = 2 ^ 8 * (2 ^ 8 * (2 ^ 8 * y 3 + y 2) + y 1) + y 0 by ring,
      Nat.testBit_two_pow_mul_add _ a0, Nat.testBit_two_pow_mul_add _ a1, Nat.testBit_two_pow_mul_add _ a2]
    by_cases h1 : i < 8
    · rw [ite_eq_left h1, show i / 8 = 0 by omega, show i % 8 = i by omega]
    · by_cases h2 : i < 16
      · rw [ite_eq_right h1, ite_eq_left (by omega), show i / 8 = 1 by omega, show i % 8 = i - 8 by omega]
      · by_cases h3 : i < 24
        · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_left (by omega), show i / 8 = 2 by omega, show i % 8 = i - 8 - 8 by omega]
        · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), show i / 8 = 3 by omega, show i % 8 = i - 8 - 8 - 8 by omega]
  have := dbit_byte h0 E (k := i / 8) (by omega) (hy _ (by omega)) (h _ (by omega)) (i % 8) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  rw [d1, ev_dim, this, key]

/-! ### the address tests -/

section address
variable {σ : Val} (h0 : σ 0 = 1) (F : Eqns σ nodes14) {e : ℕ} (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32)
include h0 F he h32

/-- the address lies in the 32 KB of working memory -/
theorem inRam_val : σ inRamId = B (e < 32768) := by
  have m : (⟨inRamId, tAnd (nots EA 15 17), 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or])
  rw [Says.eqns_get F m, Says.gate h0 (.nots h0 he 15 17 (by norm_num))]
  have : B (e / 2 ^ 15 % 2 ^ 17 = 0) = B (e < 32768) := B_congr (by omega)
  rw [this]; push_cast; ring

/-- the address lies in the 128 KB of read-only data -/
theorem inDrom_val : σ inDromId = B (131072 ≤ e ∧ e < 262144) := by
  have m : (⟨inDromId, tAnd (nots EA 18 14 ++ [EA 17]), 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  rw [Says.eqns_get F m, Says.gate h0 (.append (.nots h0 he 18 14 (by norm_num)) (.one (he 17 (by norm_num))))]
  have : B (e / 2 ^ 18 % 2 ^ 14 = 0 ∧ e.testBit 17 = true) = B (131072 ≤ e ∧ e < 262144) := B_congr (by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega)
  rw [this]; push_cast; ring

/-- the address lies in the 2 KB of the text buffer -/
theorem inText_val : σ inTextId = B (32768 ≤ e ∧ e < 34816) := by
  have m : (⟨inTextId, tAnd (tsel ++ nots EA 16 16), 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  rw [Says.eqns_get F m]
  unfold tsel
  rw [Says.gate h0 (.append (.cons (he 15 (by norm_num)) (.nots h0 he 11 4 (by norm_num))) (.nots h0 he 16 16 (by norm_num)))]
  have : B ((e.testBit 15 = true ∧ e / 2 ^ 11 % 2 ^ 4 = 0) ∧ e / 2 ^ 16 % 2 ^ 16 = 0) = B (32768 ≤ e ∧ e < 34816) := B_congr (by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega)
  rw [this]; push_cast; ring

end address

/-! ### loads -/

/-- what a load takes out of the memory word `m` that holds address `e`: the byte or halfword at its place, extended with zeros or with its
sign; 0 for halfwords and words at misaligned addresses and for all other operations -/
def loadVal (u e m : ℕ) : ℕ :=
  if u = uLW then (if e % 4 = 0 then m else 0)
  else if u = uLBU then field m (8 * (e % 4)) 8
  else if u = uLB then sext 8 (field m (8 * (e % 4)) 8)
  else if u = uLHU then (if e % 2 = 0 then field m (8 * (e % 4)) 16 else 0)
  else if u = uLH then (if e % 2 = 0 then sext 16 (field m (8 * (e % 4)) 16) else 0)
  else 0

theorem loadVal_lt {u e m : ℕ} (hm : m < 2 ^ 32) : loadVal u e m < 2 ^ 32 := by
  have a := field_lt m (8 * (e % 4)) 8
  have b := field_lt m (8 * (e % 4)) 16
  have c := sext_lt (by norm_num) a
  have d := sext_lt (by norm_num) b
  unfold loadVal
  split_ifs <;> omega

theorem ld_mem {i : ℕ} (hi : i < 32) : (⟨ldId i, loadU i, 0⟩ : Node) ∈ nodes16 := by
  unfold nodes16
  simp only [List.mem_append]
  repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)

/-- the lane literals say that the address ends in `v` -/
theorem says_lane {σ : Val} (h0 : σ 0 = 1) {e : ℕ} (he : Bits σ EA 32 e) (v : ℕ) (hv : v < 4) : Says σ (lane v) (e % 4 = v) := by
  have := Says.spell h0 he 0 2 v (by norm_num) hv
  simpa [lane] using this

section loads
variable {σ : Val} (h0 : σ 0 = 1) {u e m : ℕ} (hm : Mark σ u) (he : Bits σ EA 32 e) (hM : Bits σ mem 32 m)
  {R : Prop} [Decidable R] (hR : σ inRamId = B R) {i : ℕ} (hi : i < 32)
include h0 hm he hM hR hi

/-- the four byte lanes -/
theorem evS_loadB :
    evS σ (cat 4 (fun k => bif Nat.blt i 8 then tAnd ([uf uLBU, mem (8 * k + i), dim inRamId] ++ lane k) ++
        tAnd ([uf uLB, mem (8 * k + i), dim inRamId] ++ lane k)
      else tAnd ([uf uLB, mem (8 * k + 7), dim inRamId] ++ lane k))) =
      2 * B ((u = uLB ∨ u = uLBU ∧ i < 8) ∧ R ∧ m.testBit (8 * (e % 4) + min i 7) = true) := by
  have r : ev σ (dim inRamId) = B R := by rw [ev_dim, hR]
  rw [evS_cat]
  refine Says.sum_pick 4 (e % 4) (Nat.mod_lt _ (by norm_num)) (fun k => (u = uLB ∨ u = uLBU ∧ i < 8) ∧ R ∧ m.testBit (8 * k + min i 7) = true) _
    fun k hk => ?_
  by_cases h : i < 8
  · have hb : Nat.blt i 8 = true := by rw [Nat.blt_eq]; exact h
    have b := hM (8 * k + i) (by omega)
    rw [hb, Bool.cond_true, evS_append, Says.gate h0 (.append (.cons (Says.mark_at hm uLBU (by decide)) (.cons b (.one r))) (says_lane h0 he k hk)),
      Says.gate h0 (.append (.cons (Says.mark_at hm uLB (by decide)) (.cons b (.one r))) (says_lane h0 he k hk)), Nat.min_eq_left (by omega)]
    by_cases h1 : u = uLB
    · subst h1; simp [B, uLB, uLBU, and_comm, and_left_comm]
    · by_cases h2 : u = uLBU
      · subst h2; simp [B, uLB, uLBU, h, and_comm, and_left_comm]
      · simp [B, h1, h2]
  · have hb : Nat.blt i 8 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h
    have b := hM (8 * k + 7) (by omega)
    rw [hb, Bool.cond_false, Says.gate h0 (.append (.cons (Says.mark_at hm uLB (by decide)) (.cons b (.one r))) (says_lane h0 he k hk)), Nat.min_eq_right (by omega)]
    push_cast; rw [one_mul]; congr 1; apply B_congr
    simp only [h, and_false, or_false]; tauto

/-- the two halfword lanes -/
theorem evS_loadH :
    evS σ (cat 2 (fun h => bif Nat.blt i 16 then tAnd ([uf uLHU, mem (16 * h + i), dim inRamId] ++ lane (2 * h)) ++
        tAnd ([uf uLH, mem (16 * h + i), dim inRamId] ++ lane (2 * h))
      else tAnd ([uf uLH, mem (16 * h + 15), dim inRamId] ++ lane (2 * h)))) =
      2 * B (e % 2 = 0 ∧ (u = uLH ∨ u = uLHU ∧ i < 16) ∧ R ∧ m.testBit (16 * (e % 4 / 2) + min i 15) = true) := by
  have r : ev σ (dim inRamId) = B R := by rw [ev_dim, hR]
  rw [evS_cat]
  refine Says.sum_pick 2 (e % 4 / 2) (by omega) (fun h => e % 2 = 0 ∧ (u = uLH ∨ u = uLHU ∧ i < 16) ∧ R ∧ m.testBit (16 * h + min i 15) = true) _
    fun h hh => ?_
  have lk : e % 4 = 2 * h ↔ e % 2 = 0 ∧ e % 4 / 2 = h := by omega
  have L := (says_lane h0 he (2 * h) (by omega)).congr lk
  by_cases hi' : i < 16
  · have hb : Nat.blt i 16 = true := by rw [Nat.blt_eq]; exact hi'
    have b := hM (16 * h + i) (by omega)
    rw [hb, Bool.cond_true, evS_append, Says.gate h0 (.append (.cons (Says.mark_at hm uLHU (by decide)) (.cons b (.one r))) L),
      Says.gate h0 (.append (.cons (Says.mark_at hm uLH (by decide)) (.cons b (.one r))) L), Nat.min_eq_left (by omega)]
    by_cases h1 : u = uLH
    · subst h1; simp [B, uLH, uLHU, and_assoc, and_comm, and_left_comm]
    · by_cases h2 : u = uLHU
      · subst h2; simp [B, uLH, uLHU, hi', and_assoc, and_comm, and_left_comm]
      · simp [B, h1, h2]
  · have hb : Nat.blt i 16 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact hi'
    have b := hM (16 * h + 15) (by omega)
    rw [hb, Bool.cond_false, Says.gate h0 (.append (.cons (Says.mark_at hm uLH (by decide)) (.cons b (.one r))) L), Nat.min_eq_right (by omega)]
    push_cast; rw [one_mul]; congr 1; apply B_congr
    simp only [hi', and_false, or_false]; tauto

/-- bit `i` of what a load delivers from the working memory, when the test of the address says `R` -/
theorem ld_bit_of (G : Eqns σ nodes16) : σ (ldId i) = B (R ∧ (loadVal u e m).testBit i = true) := by
  have r : ev σ (dim inRamId) = B R := by rw [ev_dim, hR]
  rw [Says.eqns_get G (ld_mem hi)]
  unfold loadU
  simp only [evS_append]
  rw [evS_loadB h0 hm he hM hR hi, evS_loadH h0 hm he hM hR hi,
    Says.gate h0 (.append (.cons (Says.mark_at hm uLW (by decide)) (.cons (hM i hi) (.one r))) (says_lane h0 he 0 (by norm_num)))]
  have f8 := field_lt m (8 * (e % 4)) 8
  have f16 := field_lt m (8 * (e % 4)) 16
  unfold loadVal
  by_cases h1 : u = uLW
  · subst h1
    by_cases h : e % 4 = 0
    · simp [B, ite_div, uLW, uLB, uLH, uLBU, uLHU, h, and_comm]
    · simp [B, uLW, uLB, uLH, uLBU, uLHU, h]
  by_cases h2 : u = uLBU
  · subst h2
    by_cases h : i < 8
    · simp [B, ite_div, uLW, uLB, uLH, uLBU, uLHU, testBit_field, h, Nat.min_eq_left (by omega : i ≤ 7)]
    · simp [B, uLW, uLB, uLH, uLBU, uLHU, testBit_field, h]
  by_cases h3 : u = uLB
  · subst h3
    have a : (sext 8 (field m (8 * (e % 4)) 8)).testBit i = m.testBit (8 * (e % 4) + min i 7) := by
      rw [testBit_sext (by norm_num) (by norm_num) f8 hi, testBit_field]; simp
    simp [B, ite_div, uLW, uLB, uLH, uLBU, uLHU, a]
  by_cases h4 : u = uLHU
  · subst h4
    by_cases hz : e % 2 = 0
    · have q : 16 * (e % 4 / 2) = 8 * (e % 4) := by omega
      by_cases h : i < 16
      · simp [B, ite_div, uLW, uLB, uLH, uLBU, uLHU, testBit_field, h, hz, q, Nat.min_eq_left (by omega : i ≤ 15)]
      · simp [B, uLW, uLB, uLH, uLBU, uLHU, testBit_field, h, hz]
    · simp [B, uLW, uLB, uLH, uLBU, uLHU, hz]
  by_cases h5 : u = uLH
  · subst h5
    by_cases hz : e % 2 = 0
    · have q : 16 * (e % 4 / 2) = 8 * (e % 4) := by omega
      have a : (sext 16 (field m (8 * (e % 4)) 16)).testBit i = m.testBit (8 * (e % 4) + min i 15) := by
        rw [testBit_sext (by norm_num) (by norm_num) f16 hi, testBit_field]; simp
      simp [B, ite_div, uLW, uLB, uLH, uLBU, uLHU, a, hz, q]
    · simp [B, uLW, uLB, uLH, uLBU, uLHU, hz]
  simp [B, h1, h2, h3, h4, h5]

end loads

section loads_all
variable {σ : Val} (h0 : σ 0 = 1) (F : Eqns σ nodes14) (G : Eqns σ nodes16) {u e m : ℕ} (hm : Mark σ u) (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32)
  (hM : Bits σ mem 32 m)
include h0 F G hm he h32 hM

/-- loads from the working memory: the 32 load values are the bits of the loaded number when the address lies in the memory, else 0 -/
theorem ld_bits : Bits σ (d1 ldId) 32 (if e < 32768 then loadVal u e m else 0) := by
  intro i hi
  rw [d1, ev_dim, ld_bit_of h0 hm he hM (inRam_val h0 F he h32) hi G]
  by_cases h : e < 32768 <;> simp [h]

theorem ld_bits_in (h : e < 32768) : Bits σ (d1 ldId) 32 (loadVal u e m) := by
  have := ld_bits h0 F G hm he h32 hM
  rwa [ite_eq_left h] at this

end loads_all

/-- an operation that is no load: the 32 load values are 0, whatever bits the memory delivers -/
theorem ld_none {σ : Val} (h0 : σ 0 = 1) (F : Eqns σ nodes14) (G : Eqns σ nodes16) {u e : ℕ} (hm : Mark σ u) (he : Bits σ EA 32 e)
    (h32 : e < 2 ^ 32) (hM : ∀ i, i < 32 → Bool01 σ (mem i)) (hu : ¬(u = uLB ∨ u = uLH ∨ u = uLW ∨ u = uLBU ∨ u = uLHU)) :
    ∀ i, i < 32 → σ (ldId i) = 0 := by
  intro i hi
  obtain ⟨m, _, hm'⟩ := exists_bits σ mem 32 hM
  have := ld_bits h0 F G hm he h32 hm' i hi
  have z : loadVal u e m = 0 := by
    unfold loadVal
    simp only [not_or] at hu
    simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2, ite_false]
  rw [d1, ev_dim, z] at this
  simpa [B] using this

/-! ### stores of bytes and halfwords -/

/-- the memory word that a byte or halfword store leaves at address `e`: the old word `m` with the lowest byte or halfword of `d` put into
its place; 0 for a halfword at an odd address and for all other operations -/
def mergeVal (u e m d : ℕ) : ℕ :=
  if u = uSB then splice m (8 * (e % 4)) 8 d
  else if u = uSH then (if e % 2 = 0 then splice m (8 * (e % 4)) 16 d else 0)
  else 0

theorem mergeVal_lt {u e m d : ℕ} (hm : m < 2 ^ 32) : mergeVal u e m d < 2 ^ 32 := by
  unfold mergeVal
  split_ifs
  · exact splice_lt hm (by omega)
  · exact splice_lt hm (by omega)
  · norm_num
  · norm_num

theorem merge_mem {i : ℕ} (hi : i < 32) : (⟨mergeId i, mergeU i, 0⟩ : Node) ∈ nodes16 := by
  unfold nodes16
  simp only [List.mem_append]
  repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)

/-- stores of bytes and halfwords: the 32 merged values are the bits of the memory word after the store -/
theorem merge_bits {σ : Val} (h0 : σ 0 = 1) (G : Eqns σ nodes16) {u e m d : ℕ} (hm : Mark σ u) (he : Bits σ EA 32 e) (hM : Bits σ mem 32 m)
    (hd : Bits σ C 32 d) : Bits σ (d1 mergeId) 32 (mergeVal u e m d) := by
  intro i hi
  have sb : evS σ (cat 4 (fun k => tAnd ([uf uSB, bif Nat.beq (i / 8) k then C (i - 8 * k) else mem i] ++ lane k))) =
      2 * B (u = uSB ∧ (splice m (8 * (e % 4)) 8 d).testBit i = true) := by
    rw [evS_cat]
    refine Says.sum_pick 4 (e % 4) (Nat.mod_lt _ (by norm_num)) (fun k => u = uSB ∧ (splice m (8 * k) 8 d).testBit i = true) _ fun k hk => ?_
    have s : ev σ (bif Nat.beq (i / 8) k then C (i - 8 * k) else mem i) = B ((splice m (8 * k) 8 d).testBit i = true) := by
      rw [testBit_splice]
      by_cases h : i / 8 = k
      · have hb : Nat.beq (i / 8) k = true := by rw [Nat.beq_eq]; exact h
        rw [hb, Bool.cond_true, hd _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · have hb : Nat.beq (i / 8) k = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
        rw [hb, Bool.cond_false, hM _ hi]
        by_cases h' : i < 8 * k
        · rw [ite_eq_left h']
        · rw [ite_eq_right h', ite_eq_right (by omega)]
    rw [Says.gate h0 (.append (.cons (Says.mark_at hm uSB (by decide)) (.one s)) (says_lane h0 he k hk))]
    push_cast; rw [one_mul]
  have sh : evS σ (cat 2 (fun h => tAnd ([uf uSH, bif Nat.beq (i / 16) h then C (i - 16 * h) else mem i] ++ lane (2 * h)))) =
      2 * B (e % 2 = 0 ∧ u = uSH ∧ (splice m (16 * (e % 4 / 2)) 16 d).testBit i = true) := by
    rw [evS_cat]
    refine Says.sum_pick 2 (e % 4 / 2) (by omega) (fun h => e % 2 = 0 ∧ u = uSH ∧ (splice m (16 * h) 16 d).testBit i = true) _ fun h hh => ?_
    have s : ev σ (bif Nat.beq (i / 16) h then C (i - 16 * h) else mem i) = B ((splice m (16 * h) 16 d).testBit i = true) := by
      rw [testBit_splice]
      by_cases h' : i / 16 = h
      · have hb : Nat.beq (i / 16) h = true := by rw [Nat.beq_eq]; exact h'
        rw [hb, Bool.cond_true, hd _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · have hb : Nat.beq (i / 16) h = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h'
        rw [hb, Bool.cond_false, hM _ hi]
        by_cases h'' : i < 16 * h
        · rw [ite_eq_left h'']
        · rw [ite_eq_right h'', ite_eq_right (by omega)]
    rw [Says.gate h0 (.append (.cons (Says.mark_at hm uSH (by decide)) (.one s)) (says_lane h0 he (2 * h) (by omega)))]
    push_cast; rw [one_mul]; congr 1; apply B_congr
    have lk : e % 4 = 2 * h ↔ e % 2 = 0 ∧ e % 4 / 2 = h := by omega
    rw [lk]; tauto
  rw [d1, ev_dim, Says.eqns_get G (merge_mem hi)]
  unfold mergeU
  rw [evS_append, sb, sh]
  unfold mergeVal
  by_cases h1 : u = uSB
  · subst h1; simp [B, ite_div, uSB, uSH]
  by_cases h2 : u = uSH
  · subst h2
    by_cases hz : e % 2 = 0
    · have q : 16 * (e % 4 / 2) = 8 * (e % 4) := by omega
      simp [B, ite_div, uSB, uSH, hz, q]
    · simp [B, uSB, uSH, hz]
  simp [B, h1, h2]

/-! ### fault marks -/

/-- a halfword load at an odd address, or a word load at an address that is not a multiple of four -/
abbrev MisLoad (u e : ℕ) : Prop := (u = uLH ∨ u = uLHU) ∧ e % 2 ≠ 0 ∨ u = uLW ∧ e % 4 ≠ 0
/-- the same for stores -/
abbrev MisStore (u e : ℕ) : Prop := u = uSH ∧ e % 2 ≠ 0 ∨ u = uSW ∧ e % 4 ≠ 0
/-- the operation is a load -/
abbrev IsLoad (u : ℕ) : Prop := u = uLB ∨ u = uLH ∨ u = uLW ∨ u = uLBU ∨ u = uLHU
/-- the operation is a store -/
abbrev IsStore (u : ℕ) : Prop := u = uSB ∨ u = uSH ∨ u = uSW

theorem Says.bit0_iff (e : ℕ) : e.testBit 0 = true ↔ e % 2 ≠ 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
theorem Says.bit1_iff (e : ℕ) : e.testBit 1 = true ↔ 2 ≤ e % 4 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega

section faults14
variable {σ : Val} (h0 : σ 0 = 1) (F : Eqns σ nodes14) {u e : ℕ} (hm : Mark σ u) (he : Bits σ EA 32 e)
include h0 F hm he

/-- the mark of a misaligned load -/
theorem misld_val : σ misldId = B (MisLoad u e) := by
  have m : (⟨misldId, tAnd [anyOf [uLH, uLHU], EA 0] ++ tAnd [uf uLW, EA 0] ++ tAnd [uf uLW, neg (EA 0), EA 1], 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  have hh : ev σ (anyOf [uLH, uLHU]) = B (u = uLH ∨ u = uLHU) := by
    rw [ev_anyOf hm _ (by decide) (by decide)]; exact B_congr (by simp)
  have b0 : ev σ (EA 0) = B (e % 2 ≠ 0) := by rw [he 0 (by norm_num)]; exact B_congr (Says.bit0_iff e)
  have b1 : ev σ (EA 1) = B (2 ≤ e % 4) := by rw [he 1 (by norm_num)]; exact B_congr (Says.bit1_iff e)
  rw [Says.eqns_get F m, evS_append, evS_append, Says.gate h0 (.cons hh (.one b0)), Says.gate h0 (.cons (Says.mark_at hm uLW (by decide)) (.one b0)),
    Says.gate h0 (.cons (Says.mark_at hm uLW (by decide)) (.cons (Says.ev_not h0 b0) (.one b1)))]
  by_cases h1 : u = uLW
  · subst h1
    have : ¬(uLW = uLH ∨ uLW = uLHU) := by decide
    by_cases h2 : e % 2 = 0 <;> by_cases h3 : 2 ≤ e % 4
    · simp [B, this, h2, h3]; omega
    · simp [B, this, h2, h3]; omega
    · simp [B, this, h2]; omega
    · simp [B, this, h2]; omega
  · simp [B, ite_div, MisLoad, h1]

/-- the mark of a misaligned store -/
theorem misst_val : σ misstId = B (MisStore u e) := by
  have m : (⟨misstId, tAnd [uf uSH, EA 0] ++ tAnd [uf uSW, EA 0] ++ tAnd [uf uSW, neg (EA 0), EA 1], 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  have b0 : ev σ (EA 0) = B (e % 2 ≠ 0) := by rw [he 0 (by norm_num)]; exact B_congr (Says.bit0_iff e)
  have b1 : ev σ (EA 1) = B (2 ≤ e % 4) := by rw [he 1 (by norm_num)]; exact B_congr (Says.bit1_iff e)
  rw [Says.eqns_get F m, evS_append, evS_append, Says.gate h0 (.cons (Says.mark_at hm uSH (by decide)) (.one b0)), Says.gate h0 (.cons (Says.mark_at hm uSW (by decide)) (.one b0)),
    Says.gate h0 (.cons (Says.mark_at hm uSW (by decide)) (.cons (Says.ev_not h0 b0) (.one b1)))]
  by_cases h1 : u = uSW
  · subst h1
    have : ¬uSW = uSH := by decide
    by_cases h2 : e % 2 = 0 <;> by_cases h3 : 2 ≤ e % 4
    · simp [B, this, h2, h3]; omega
    · simp [B, this, h2, h3]; omega
    · simp [B, this, h2]; omega
    · simp [B, this, h2]; omega
  · simp [B, ite_div, MisStore, h1]

end faults14

section faults16
variable {σ : Val} (h0 : σ 0 = 1) (F : Eqns σ nodes14) (G : Eqns σ nodes16) {u e : ℕ} (hm : Mark σ u) (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32)
include h0 F G hm he h32

/-- the mark of a load outside of all readable memories (working memory, read-only data, text buffer), at an aligned address -/
theorem oorld_val :
    σ oorldId = B (IsLoad u ∧ ¬MisLoad u e ∧ ¬(e < 32768) ∧ ¬(131072 ≤ e ∧ e < 262144) ∧ ¬(32768 ≤ e ∧ e < 34816)) := by
  have m : (⟨oorldId, tAnd [loadsF, neg (dim misldId)] ++ tAnd [loadsF, neg (dim misldId), dim inRamId] (-1) ++
     tAnd [loadsF, neg (dim misldId), dim inDromId] (-1) ++ tAnd [loadsF, neg (dim misldId), dim inTextId] (-1), 0⟩ : Node) ∈ nodes16 := by
    unfold nodes16; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or])
  have l : ev σ loadsF = B (IsLoad u) := by
    unfold loadsF; rw [ev_anyOf hm _ (by decide) (by decide)]; exact B_congr (by simp [IsLoad])
  have a : ev σ (neg (dim misldId)) = B (¬MisLoad u e) := Says.ev_not h0 (by rw [ev_dim]; exact misld_val h0 F hm he)
  have r : ev σ (dim inRamId) = B (e < 32768) := by rw [ev_dim]; exact inRam_val h0 F he h32
  have d : ev σ (dim inDromId) = B (131072 ≤ e ∧ e < 262144) := by rw [ev_dim]; exact inDrom_val h0 F he h32
  have t : ev σ (dim inTextId) = B (32768 ≤ e ∧ e < 34816) := by rw [ev_dim]; exact inText_val h0 F he h32
  rw [Says.eqns_get G m, evS_append, evS_append, evS_append, Says.gate h0 (.cons l (.one a)), Says.gate h0 (.cons l (.cons a (.one r))),
    Says.gate h0 (.cons l (.cons a (.one d))), Says.gate h0 (.cons l (.cons a (.one t)))]
  by_cases h1 : IsLoad u ∧ ¬MisLoad u e
  · by_cases c1 : e < 32768
    · have c2 : ¬(131072 ≤ e ∧ e < 262144) := by omega
      have c3 : ¬(32768 ≤ e ∧ e < 34816) := by omega
      simp only [B, h1.1, h1.2, c1, c2, c3, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false]; norm_num
    · by_cases c2 : 131072 ≤ e ∧ e < 262144
      · have c3 : ¬(32768 ≤ e ∧ e < 34816) := by omega
        simp only [B, h1.1, h1.2, c1, c2, c3, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false]; norm_num
      · by_cases c3 : 32768 ≤ e ∧ e < 34816
        · simp only [B, h1.1, h1.2, c1, c2, c3, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false]; norm_num
        · simp only [B, h1.1, h1.2, c1, c2, c3, not_false_eq_true, and_true, and_false, ite_true, ite_false]; norm_num
  · rw [B_false h1, B_false fun h => h1 ⟨h.1, h.2.1⟩, B_false fun h => h1 ⟨h.1, h.2.1⟩, B_false fun h => h1 ⟨h.1, h.2.1⟩, B_false fun h => h1 ⟨h.1, h.2.1⟩]
    norm_num

/-- the mark of a store outside of the working memory, at an aligned address -/
theorem oorst_val : σ oorstId = B (IsStore u ∧ ¬MisStore u e ∧ ¬(e < 32768)) := by
  have m : (⟨oorstId, tAnd [storesF, neg (dim misstId)] ++ tAnd [storesF, neg (dim misstId), dim inRamId] (-1), 0⟩ : Node) ∈ nodes16 := by
    unfold nodes16; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  have l : ev σ storesF = B (IsStore u) := by
    unfold storesF; rw [ev_anyOf hm _ (by decide) (by decide)]; exact B_congr (by simp [IsStore])
  have a : ev σ (neg (dim misstId)) = B (¬MisStore u e) := Says.ev_not h0 (by rw [ev_dim]; exact misst_val h0 F hm he)
  have r : ev σ (dim inRamId) = B (e < 32768) := by rw [ev_dim]; exact inRam_val h0 F he h32
  rw [Says.eqns_get G m, evS_append, Says.gate h0 (.cons l (.one a)), Says.gate h0 (.cons l (.cons a (.one r)))]
  by_cases h1 : IsStore u ∧ ¬MisStore u e
  · by_cases c1 : e < 32768
    · simp only [B, h1.1, h1.2, c1, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false]; norm_num
    · simp only [B, h1.1, h1.2, c1, not_false_eq_true, and_true, and_false, ite_true, ite_false]; norm_num
  · rw [B_false h1, B_false fun h => h1 ⟨h.1, h.2.1⟩, B_false fun h => h1 ⟨h.1, h.2.1⟩]
    norm_num

end faults16

section faults10
variable {σ : Val} (h0 : σ 0 = 1) (D : Eqns σ nodes10) {u : ℕ}
include h0 D

/-- the mark of an instruction word that the machine does not know -/
theorem f0_val (hm : Mark σ u) : σ f0Id = B (u = uILLEGAL) := by
  have m : (⟨f0Id, tAnd [uf uILLEGAL], 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  rw [Says.eqns_get D m, Says.gate h0 (.one (Says.mark_at hm uILLEGAL (by decide)))]; push_cast; ring

/-- the mark of EBREAK -/
theorem f1_val (hm : Mark σ u) : σ f1Id = B (u = uEBREAK) := by
  have m : (⟨f1Id, tAnd [uf uEBREAK], 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  rw [Says.eqns_get D m, Says.gate h0 (.one (Says.mark_at hm uEBREAK (by decide)))]; push_cast; ring

/-- the number of the environment call is 1 -/
theorem a7one_val {a : ℕ} (ha : Bits σ A 32 a) (h32 : a < 2 ^ 32) : σ a7oneId = B (a = 1) := by
  have m : (⟨a7oneId, tAnd (litsOf (row A 0 32) 1), 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or])
  rw [Says.eqns_get D m, Says.gate h0 (.spell h0 ha 0 32 1 (by norm_num) (by norm_num))]
  have : B (a / 2 ^ 0 % 2 ^ 32 = 1) = B (a = 1) := B_congr (by omega)
  rw [this]; push_cast; ring

/-- the number of the environment call is 93 -/
theorem a7exit_val {a : ℕ} (ha : Bits σ A 32 a) (h32 : a < 2 ^ 32) : σ a7exitId = B (a = 93) := by
  have m : (⟨a7exitId, tAnd (litsOf (row A 0 32) 93), 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  rw [Says.eqns_get D m, Says.gate h0 (.spell h0 ha 0 32 93 (by norm_num) (by norm_num))]
  have : B (a / 2 ^ 0 % 2 ^ 32 = 93) = B (a = 93) := B_congr (by omega)
  rw [this]; push_cast; ring

/-- the mark of an environment call with a number other than 1 and 93 -/
theorem f7_val (E : Eqns σ nodes12) (hm : Mark σ u) {a : ℕ} (ha : Bits σ A 32 a) (h32 : a < 2 ^ 32) :
    σ f7Id = B (u = uECALL ∧ a ≠ 1 ∧ a ≠ 93) := by
  have m : (⟨f7Id, tAnd [uf uECALL] ++ tAnd [uf uECALL, dim a7oneId] (-1) ++ tAnd [uf uECALL, dim a7exitId] (-1), 0⟩ : Node) ∈ nodes12 := by
    unfold nodes12; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or])
  have x : ev σ (dim a7oneId) = B (a = 1) := by rw [ev_dim]; exact a7one_val h0 D ha h32
  have y : ev σ (dim a7exitId) = B (a = 93) := by rw [ev_dim]; exact a7exit_val h0 D ha h32
  have w := Says.mark_at hm uECALL (by decide)
  rw [Says.eqns_get E m, evS_append, evS_append, Says.gate h0 (.one w), Says.gate h0 (.cons w (.one x)), Says.gate h0 (.cons w (.one y))]
  by_cases h1 : u = uECALL
  · by_cases h2 : a = 1
    · subst h2; simp [B, h1]
    · by_cases h3 : a = 93
      · subst h3; simp [B, h1]
      · simp [B, h1, h2, h3]
  · simp [B, h1]

end faults10

/-! ### the branch decision and bad jump targets -/

/-- the branch is taken, when `p` says that the registers are equal, `q` that the first is smaller as a signed number and `r` that it is
smaller as an unsigned number -/
abbrev Taken (u : ℕ) (p q r : Prop) : Prop :=
  u = uBEQ ∧ p ∨ u = uBNE ∧ ¬p ∨ u = uBLT ∧ q ∨ u = uBGE ∧ ¬q ∨ u = uBLTU ∧ r ∨ u = uBGEU ∧ ¬r

/-- the branch decision, from the three comparisons -/
theorem taken_val {σ : Val} (h0 : σ 0 = 1) (G : Eqns σ nodes16) {u : ℕ} (hm : Mark σ u) {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (hp : σ eqId = B p) (hq : σ sltId = B q) (hr : σ sltuId = B r) : σ takenId = B (Taken u p q r) := by
  have m : (⟨takenId, tAnd [uf uBEQ, dim eqId] ++ tAnd [uf uBNE, neg (dim eqId)] ++ tAnd [uf uBLT, dim sltId] ++ tAnd [uf uBGE, neg (dim sltId)] ++
     tAnd [uf uBLTU, dim sltuId] ++ tAnd [uf uBGEU, neg (dim sltuId)], 0⟩ : Node) ∈ nodes16 := by
    unfold nodes16; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  have p1 : ev σ (dim eqId) = B p := by rw [ev_dim, hp]
  have q1 : ev σ (dim sltId) = B q := by rw [ev_dim, hq]
  have r1 : ev σ (dim sltuId) = B r := by rw [ev_dim, hr]
  rw [Says.eqns_get G m]
  simp only [evS_append]
  rw [Says.gate h0 (.cons (Says.mark_at hm uBEQ (by decide)) (.one p1)), Says.gate h0 (.cons (Says.mark_at hm uBNE (by decide)) (.one (Says.ev_not h0 p1))),
    Says.gate h0 (.cons (Says.mark_at hm uBLT (by decide)) (.one q1)), Says.gate h0 (.cons (Says.mark_at hm uBGE (by decide)) (.one (Says.ev_not h0 q1))),
    Says.gate h0 (.cons (Says.mark_at hm uBLTU (by decide)) (.one r1)), Says.gate h0 (.cons (Says.mark_at hm uBGEU (by decide)) (.one (Says.ev_not h0 r1)))]
  by_cases h1 : u = uBEQ
  · subst h1; simp [B, ite_div, Taken, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]
  by_cases h2 : u = uBNE
  · subst h2; simp [B, Taken, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]; split_ifs <;> norm_num
  by_cases h3 : u = uBLT
  · subst h3; simp [B, ite_div, Taken, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]
  by_cases h4 : u = uBGE
  · subst h4; simp [B, Taken, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]; split_ifs <;> norm_num
  by_cases h5 : u = uBLTU
  · subst h5; simp [B, ite_div, Taken, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]
  by_cases h6 : u = uBGEU
  · subst h6; simp [B, Taken, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]; split_ifs <;> norm_num
  simp [B, Taken, h1, h2, h3, h4, h5, h6]

/-- the mark of a bad jump target: a computed target that is not a word of the code memory (its bit 0 does not count), or a taken branch or a
jump whose target the decoder has marked as bad (`s`, held by the spare bit 6 of the instruction word) -/
theorem f6_val {σ : Val} (h0 : σ 0 = 1) (H : Eqns σ nodes18) {u e : ℕ} (hm : Mark σ u) (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32)
    {s t : Prop} [Decidable s] [Decidable t] (hs : ev σ (spare 6) = B s) (ht : σ takenId = B t) (hb : t → u ≠ uJAL ∧ u ≠ uJALR) :
    σ f6Id = B (u = uJALR ∧ ¬(e % 4 < 2 ∧ 262144 ≤ e ∧ e < 524288) ∨ u = uJAL ∧ s ∨ t ∧ s) := by
  have m : (⟨f6Id, tAnd [uf uJALR, EA 1] ++ tAnd [uf uJALR, neg (EA 1)] ++ tAnd ([uf uJALR, neg (EA 1)] ++ nots EA 19 13 ++ [EA 18]) (-1) ++
    tAnd [uf uJAL, spare 6] ++ tAnd [dim takenId, spare 6], 0⟩ : Node) ∈ nodes18 := by
    unfold nodes18; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or])
  have b1 : ev σ (EA 1) = B (2 ≤ e % 4) := by rw [he 1 (by norm_num)]; exact B_congr (Says.bit1_iff e)
  have t1 : ev σ (dim takenId) = B t := by rw [ev_dim, ht]
  have w := Says.mark_at hm uJALR (by decide)
  have range : (e / 2 ^ 19 % 2 ^ 13 = 0 ∧ e.testBit 18 = true) ↔ (262144 ≤ e ∧ e < 524288) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
  have last : Says σ ([uf uJALR, neg (EA 1)] ++ nots EA 19 13 ++ [EA 18]) (u = uJALR ∧ e % 4 < 2 ∧ 262144 ≤ e ∧ e < 524288) := by
    refine ((Says.append (.append (.cons w (.one (Says.ev_not h0 b1))) (.nots h0 he 19 13 (by norm_num))) (.one (he 18 (by norm_num)))).congr ?_)
    rw [← range, not_le]; tauto
  rw [Says.eqns_get H m]
  simp only [evS_append]
  rw [Says.gate h0 (.cons w (.one b1)), Says.gate h0 (.cons w (.one (Says.ev_not h0 b1))), Says.gate h0 last,
    Says.gate h0 (.cons (Says.mark_at hm uJAL (by decide)) (.one hs)), Says.gate h0 (.cons t1 (.one hs))]
  by_cases h1 : u = uJALR
  · have ht' : ¬t := fun h => (hb h).2 h1
    subst h1
    have e1 : ¬uJALR = uJAL := by decide
    by_cases c : 2 ≤ e % 4
    · have c' : ¬e % 4 < 2 := by omega
      simp [B, e1, ht', c, c']
    · have c' : e % 4 < 2 := by omega
      by_cases c2 : 262144 ≤ e ∧ e < 524288
      · simp [B, e1, ht', c, c', c2]
      · simp only [B, e1, ht', c, c', c2, true_and, false_and, and_false, not_false_eq_true, or_false, ite_true, ite_false]; norm_num
  · by_cases h2 : u = uJAL
    · have ht' : ¬t := fun h => (hb h).1 h2
      subst h2
      have e1 : ¬uJAL = uJALR := by decide
      simp [B, ite_div, e1, ht']
    · simp [B, ite_div, h1, h2]

end Chip
