/-
Chip.Counters: the counters of the machine.  Each is kept as a power of one half: after `k` counted tokens since the last reset the value is
`(1/2)^k`.  The first layer turns it into a row of marks, mark `m` saying that more than `m` tokens were counted, and their sum is the count.
-/
import Chip.Says

open scoped BigOperators

namespace Chip

/-- a counter `x` stands at `n`: either the token is a reset (and `n = 0`), or it is not and the counter holds `(1/2)^n` -/
def Count (σ : Val) (x reset : Form) (n : ℕ) : Prop := (ev σ reset = 1 ∧ n = 0) ∨ (ev σ reset = 0 ∧ ev σ x = (1 / 2 : ℚ) ^ n)

/-- the gate of a small power of two: `7 - 8 * 2^m / 2^k` is at least 3 for `m < k` and at most -1 for `k ≤ m`, so the difference of the two units
is 1 or 0, although the numbers inside are fractions -/
theorem power_gate (m k : ℕ) :
    max (7 - 8 * 2 ^ m * (1 / 2 : ℚ) ^ k) 0 - max (6 - 8 * 2 ^ m * (1 / 2 : ℚ) ^ k) 0 = B (m < k) := by
  have hp : (0 : ℚ) < (1 / 2) ^ k := by positivity
  by_cases h : m < k
  · have e : (2 : ℚ) ^ m * (1 / 2) ^ k ≤ 1 / 2 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      have : (2 : ℚ) ^ m * (1 / 2) ^ (m + d + 1) = (1 / 2) ^ (d + 1) := by
        rw [show m + d + 1 = m + (d + 1) by ring, pow_add, ← mul_assoc, ← mul_pow]; norm_num
      rw [this, pow_succ]
      have : (1 / 2 : ℚ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have a : 8 * 2 ^ m * (1 / 2 : ℚ) ^ k ≤ 4 := by rw [mul_assoc]; linarith
    rw [max_eq_left (by linarith), max_eq_left (by linarith), B_true h]; ring
  · have e : (1 : ℚ) ≤ 2 ^ m * (1 / 2) ^ k := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
      have : (2 : ℚ) ^ (k + d) * (1 / 2) ^ k = 2 ^ d := by
        rw [pow_add, mul_right_comm, ← mul_pow]; norm_num
      rw [this]; exact one_le_pow₀ (by norm_num)
    have a : 8 ≤ 8 * 2 ^ m * (1 / 2 : ℚ) ^ k := by rw [mul_assoc]; linarith
    rw [max_eq_right (by linarith), max_eq_right (by linarith), B_false h]; ring

/-- one mark of a counter: more than `m` tokens were counted -/
theorem evS_thermo {σ : Val} (h0 : σ 0 = 1) {x reset : Form} {n : ℕ} (h : Count σ x reset n) (m : ℕ) :
    evS σ (thermo x reset m) = 2 * B (m < n) := by
  unfold thermo
  simp only [evS_cons, evS_nil, evU, ev_append, ev_smul, ev_cst σ h0, ev_neg σ h0]
  rcases h with ⟨hr, rfl⟩ | ⟨hr, hx⟩
  · rw [hr]; simp [B]
  · have := power_gate m n
    rw [hr, hx, ← this]
    have e1 : ((7 : ℤ) : ℚ) + ((-(8 * 2 ^ m) : ℤ) : ℚ) * (1 / 2) ^ n = 7 - 8 * 2 ^ m * (1 / 2) ^ n := by push_cast; ring
    have e2 : ((6 : ℤ) : ℚ) + ((-(8 * 2 ^ m) : ℤ) : ℚ) * (1 / 2) ^ n = 6 - 8 * 2 ^ m * (1 / 2) ^ n := by push_cast; ring
    rw [e1, e2]; push_cast; ring

/-- the marks of a counter add up to its count, as far as there are marks -/
theorem ev_marks {σ : Val} (f : ℕ → ℕ) (n N : ℕ) (h : ∀ m, m < N → σ (f m) = B (m < n)) :
    ev σ (sum (row (d1 f) 0 N)) = ((min n N : ℕ) : ℚ) := by
  rw [ev_sum_row]
  have : ∀ M, M ≤ N → ∑ i ∈ Finset.range M, ev σ (d1 f (0 + i)) = ((min n M : ℕ) : ℚ) := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      rw [Finset.sum_range_succ, ih (by omega), Nat.zero_add, d1, ev_dim, h M (by omega)]
      by_cases hh : M < n
      · rw [B_true hh, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]; push_cast; ring
      · rw [B_false hh, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]; ring
  exact this N le_rfl

section
variable {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes2)
include h0 E

/-- instructions finished since the last jump -/
theorem cnt_val {n : ℕ} (h : Count σ xn isJR n) : ∀ m, m < 63 → σ (cntId m) = B (m < n) := by
  intro m hm
  have : (⟨cntId m, thermo xn isJR m, 0⟩ : Node) ∈ nodes2 := by
    unfold nodes2
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl ((mem_cat 63).2 ⟨m, hm, List.mem_singleton.2 rfl⟩)))
  rw [Says.eqns_get E this, evS_thermo h0 h]; ring

/-- tokens since the start of the record -/
theorem jt_val {j : ℕ} (h : Count σ xj recStart j) : ∀ m, m < 66 → σ (jtId m) = B (m < j) := by
  intro m hm
  have : (⟨jtId m, thermo xj recStart m, 0⟩ : Node) ∈ nodes2 := by
    unfold nodes2
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr ((mem_cat 66).2 ⟨m, hm, List.mem_singleton.2 rfl⟩)))
  rw [Says.eqns_get E this, evS_thermo h0 h]; ring

/-- tokens since the last digit of a quotient, or since the start of the record -/
theorem vt_val {v : ℕ} (h : Count σ xv vReset v) : ∀ m, m < 3 → σ (vtId m) = B (m < v) := by
  intro m hm
  have : (⟨vtId m, thermo xv vReset m, 0⟩ : Node) ∈ nodes2 := by
    unfold nodes2
    simp only [List.mem_append]
    exact Or.inl (Or.inr ((mem_cat 3).2 ⟨m, hm, List.mem_singleton.2 rfl⟩))
  rw [Says.eqns_get E this, evS_thermo h0 h]; ring

theorem nInt_val {n : ℕ} (h : Count σ xn isJR n) : ev σ nInt = ((min n 63 : ℕ) : ℚ) := ev_marks cntId n 63 (cnt_val h0 E h)
theorem jInt_val {j : ℕ} (h : Count σ xj recStart j) : ev σ jInt = ((min j 66 : ℕ) : ℚ) := ev_marks jtId j 66 (jt_val h0 E h)
theorem vInt_val {v : ℕ} (h : Count σ xv vReset v) : ev σ vInt = ((min v 3 : ℕ) : ℚ) := ev_marks vtId v 3 (vt_val h0 E h)

/-- the mark "the machine writes the next token", from the run mark, the halt token and the token that ends a call: it is 1 during a run -/
theorem owner_val {r h t : Prop} [Decidable r] [Decidable h] [Decidable t] (hr : ev σ running = B r) (hh : ev σ isHALT = B h)
    (ht : ev σ isTCC = B t) (hx : ¬(r ∧ h)) (hy : ¬(h ∧ t)) : σ ownerId = B (r ∨ h ∨ t) := by
  have : (⟨ownerId, tAnd [running] ++ tAnd [isHALT] ++ tAnd [isTCC, neg running], 0⟩ : Node) ∈ nodes2 := by
    unfold nodes2; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true])
  rw [Says.eqns_get E this, evS_append, evS_append, Says.gate h0 (.one hr), Says.gate h0 (.one hh), Says.gate h0 (.cons ht (.one (Says.ev_not h0 hr)))]
  by_cases a : r <;> by_cases b : h <;> by_cases c : t <;> simp_all [B]

/-- the mark "this text token goes into the buffer" -/
theorem capw_val {t a s : Prop} [Decidable t] [Decidable a] [Decidable s] (ht : ev σ isText = B t) (ha : ev σ armed = B a)
    (hs : ev σ isTCO = B s) : σ capwId = B (t ∧ a ∧ ¬s) := by
  have : (⟨capwId, tAnd [isText, armed, neg isTCO], 0⟩ : Node) ∈ nodes2 := by
    unfold nodes2; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or])
  rw [Says.eqns_get E this, Says.gate h0 (.cons ht (.cons ha (.one (Says.ev_not h0 hs))))]; push_cast; ring

end

end Chip
