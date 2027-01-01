/-
Chip.DigitSums: sums of columns.

A column is a number that belongs to a place `16 ^ k` and may be larger than 15.  A circuit that adds many columns first splits each into its
own digit and a carry for the next place, and then adds the digits and the carries.  This changes the sum only by a multiple of `16 ^ n`.
Products of numbers are sums of columns as well: the product of digit `i` and digit `j` belongs to place `i + j`.
-/
import Chip.MulCols

open scoped BigOperators

namespace Chip

/-! ### numbers with large digits -/

theorem num_congr {s t : ℕ → ℕ} {n : ℕ} (h : ∀ k, k < n → s k = t k) : num s n = num t n :=
  Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

theorem num_const_zero (n : ℕ) : num (fun _ => 0) n = 0 := by simp [num]

theorem num_mul (c : ℕ) (s : ℕ → ℕ) (n : ℕ) : num (fun k => c * s k) n = c * num s n := by
  simp only [num, Finset.mul_sum, Nat.mul_assoc]

theorem num_finsum {ι : Type} (S : Finset ι) (f : ι → ℕ → ℕ) (n : ℕ) : num (fun k => ∑ i ∈ S, f i k) n = ∑ i ∈ S, num (f i) n := by
  simp only [num, Finset.sum_mul]; exact Finset.sum_comm

/-- the places from `m` on make a multiple of `16 ^ m` -/
theorem num_split (s : ℕ → ℕ) (m r : ℕ) : num s (m + r) = num s m + 16 ^ m * num (fun k => s (m + k)) r := by
  induction r with
  | zero => simp [num_zero]
  | succ r ih => rw [← Nat.add_assoc, num_succ, ih, num_succ, pow_add]; ring

/-- the lowest `m` places decide the number modulo `16 ^ m` -/
theorem num_mod {s : ℕ → ℕ} {m n : ℕ} (h : m ≤ n) : num s n % 16 ^ m = num s m % 16 ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [num_split, Nat.add_mul_mod_self_left]

/-- the digits of a number, by the name that the multiplier uses for them -/
theorem num_dg {a n : ℕ} (h : a < 16 ^ n) : num (dg a) n = a := (num_hex a n).trans (Nat.mod_eq_of_lt h)

/-- digits and carries together make the sum of the columns, up to the carry out of the top place -/
theorem num_digSum (c : ℕ → ℕ) (n : ℕ) : num (digSum c) (n + 1) + c n / 16 * 16 ^ (n + 1) = num c (n + 1) := by
  induction n with
  | zero =>
    have := Nat.div_add_mod (c 0) 16
    simp [num, digSum]; omega
  | succ n ih =>
    have h := Nat.div_add_mod (c (n + 1)) 16
    have e : digSum c (n + 1) = c (n + 1) % 16 + c n / 16 := by simp [digSum]
    rw [num_succ (digSum c), num_succ c (n + 1), ← ih, e, pow_succ 16 (n + 1)]
    have : c (n + 1) * 16 ^ (n + 1) = (16 * (c (n + 1) / 16) + c (n + 1) % 16) * 16 ^ (n + 1) := by rw [h]
    rw [this]; ring

/-- modulo `16 ^ n` the digits and carries make the sum of the columns -/
theorem num_digSum_mod (c : ℕ → ℕ) (n : ℕ) : num (digSum c) n % 16 ^ n = num c n % 16 ^ n := by
  cases n with
  | zero => simp [Nat.mod_one]
  | succ n => rw [← num_digSum c n, Nat.add_mul_mod_self_right]

/-- the low bits of two numbers agree when their remainders do -/
theorem testBit_of_mod {a b n i : ℕ} (h : a % 2 ^ n = b % 2 ^ n) (hi : i < n) : a.testBit i = b.testBit i := by
  have h1 := Nat.testBit_mod_two_pow a n i
  have h2 := Nat.testBit_mod_two_pow b n i
  rw [decide_eq_true hi, Bool.true_and] at h1 h2
  rw [← h1, ← h2, h]

/-! ### products of digits -/

/-- numbers that are written from place `c` on -/
theorem num_place (g : ℕ → ℕ) {m c n : ℕ} (h : c + m ≤ n) :
    num (fun k => if c ≤ k ∧ k - c < m then g (k - c) else 0) n = 16 ^ c * num g m := by
  unfold num
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have : (Finset.range n).filter (fun k => c ≤ k ∧ k - c < m) = Finset.Ico c (c + m) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Nat.add_sub_cancel_left, pow_add]; ring

/-- The products `x i * y j`, split into two digits that are written at the places `c + i + j` and `c + i + j + 1`, make the product of the two
numbers, times `16 ^ c`. -/
theorem num_products (x y : ℕ → ℕ) {p q c n : ℕ} (h : c + p + q ≤ n) :
    num (fun k => (∑ i ∈ Finset.range p, if c + i ≤ k ∧ k - (c + i) < q then x i * y (k - (c + i)) % 16 else 0) +
      ∑ i ∈ Finset.range p, if c + i + 1 ≤ k ∧ k - (c + i + 1) < q then x i * y (k - (c + i + 1)) / 16 else 0) n =
      16 ^ c * (num x p * num y q) := by
  rw [num_add, num_finsum, num_finsum]
  have e1 : ∀ i ∈ Finset.range p, num (fun k => if c + i ≤ k ∧ k - (c + i) < q then x i * y (k - (c + i)) % 16 else 0) n =
      16 ^ (c + i) * num (fun j => x i * y j % 16) q := fun i hi =>
    num_place (fun j => x i * y j % 16) (by have := Finset.mem_range.mp hi; omega)
  have e2 : ∀ i ∈ Finset.range p, num (fun k => if c + i + 1 ≤ k ∧ k - (c + i + 1) < q then x i * y (k - (c + i + 1)) / 16 else 0) n =
      16 ^ (c + i + 1) * num (fun j => x i * y j / 16) q := fun i hi =>
    num_place (fun j => x i * y j / 16) (by have := Finset.mem_range.mp hi; omega)
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← Finset.sum_add_distrib]
  have e3 : ∀ i ∈ Finset.range p, 16 ^ (c + i) * num (fun j => x i * y j % 16) q + 16 ^ (c + i + 1) * num (fun j => x i * y j / 16) q =
      16 ^ c * (x i * 16 ^ i * num y q) := by
    intro i _
    have : num (fun j => x i * y j % 16) q + 16 * num (fun j => x i * y j / 16) q = x i * num y q := by
      rw [← num_mul 16, ← num_mul (x i), ← num_add]
      exact num_congr fun j _ => Nat.mod_add_div _ _
    calc _ = 16 ^ (c + i) * (num (fun j => x i * y j % 16) q + 16 * num (fun j => x i * y j / 16) q) := by rw [pow_succ]; ring
      _ = _ := by rw [this, pow_add]; ring
  rw [Finset.sum_congr rfl e3, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

/-- the 16 columns of a product add up to the product -/
theorem colN_sum {x b : ℕ} (hx : x < 2 ^ 32) (hb : b < 2 ^ 32) : num (colN x b) 16 = x * b := by
  have key := num_products (dg x) (dg b) (p := 8) (q := 8) (c := 0) (n := 16) (by norm_num)
  rw [pow_zero, Nat.one_mul, num_dg (n := 8) hx, num_dg (n := 8) hb] at key
  rw [← key]
  apply num_congr
  intro k _
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · unfold pr; rw [Nat.zero_add]
  · unfold pr; rw [show k - 1 - i = k - (0 + i + 1) by omega, Nat.zero_add]

/-- the lower 8 columns of a product decide it modulo `2 ^ 32` -/
theorem colN_low_sum {x b : ℕ} (hx : x < 2 ^ 32) (hb : b < 2 ^ 32) : num (colN x b) 8 % 2 ^ 32 = x * b % 2 ^ 32 := by
  rw [← colN_sum hx hb]; exact (num_mod (m := 8) (n := 16) (by norm_num)).symm

/-! ### an adder whose upper digits may be idle -/

/-- an adder in which every digit has either one chosen entry, with the sum `s k`, or none, and then `s k` is 0 -/
theorem adder_mixed {σ : Val} (h0 : σ 0 = 1) {base cout n hi : ℕ} {res : ℕ → ℕ} {forms : ℕ → List (Form × List Form)} {s : ℕ → ℕ}
    (hhi : hi ≤ 30) (h1 : ∀ k, k < n → Eqns σ (stage1 base forms hi k)) (h2 : Eqns σ (stage2 base res cout n))
    (hs : ∀ k, k < n → Sel σ hi (s k) (forms k) ∨ (Idle σ hi (forms k) ∧ s k = 0)) :
    (∀ i, i < 4 * n → σ (res i) = B ((num s n).testBit i = true)) ∧ σ cout = B (16 ^ n ≤ num s n) := by
  have hle : ∀ k, k < n → s k ≤ 30 := by
    intro k hk
    rcases hs k hk with h | ⟨_, h⟩
    · exact h.le.trans hhi
    · omega
  refine stage2_active h0 h2 (fun k hk => ?_) (fun k hk => ?_) (fun k hk b hb => ?_) (fun k hk => (hle k hk).trans (by norm_num))
    (fun k _ hk => hle k hk)
  · rcases hs k hk with h | ⟨h, e⟩
    · exact (stage1_sel h0 (h1 k hk) h).1
    · rw [(stage1_idle h0 (h1 k hk) h).1, e, B_false (by norm_num)]
  · rcases hs k hk with h | ⟨h, e⟩
    · exact (stage1_sel h0 (h1 k hk) h).2.1
    · rw [(stage1_idle h0 (h1 k hk) h).2.1, e, B_false (by norm_num)]
  · rcases hs k hk with h | ⟨h, e⟩
    · exact (stage1_sel h0 (h1 k hk) h).2.2 b hb
    · rw [(stage1_idle h0 (h1 k hk) h).2.2 b hb, e, B_false (by simp)]

end Chip
