/-
Chip.LibStep: one step of a recurrent layer as the published code does it, line by line, in 32 bits.  The main proof uses two rules about this step, one for the state (`StateRule`) and one for what is read from it
(`ReadRule`); here they are proven from the single operations.
The code is `torch_recurrent_gated_delta_rule` with `l2norm`, and the lines of the layer that make the write gate and the decay (modeling_qwen3_5.py of transformers 5.27.1).
Every operation has the limits of the format (`Lim`); so the rules speak about entries of the state that are well inside the range.
-/
import Chip.LibLow

open scoped BigOperators

namespace Chip

/-! ### the definitions -/

/-- the 128 products `x i * y i`; the code adds them up -/
def products (x y : ℕ → ℚ) : List ℚ := (List.range 128).map fun i => x i * y i

/-- `l2norm` of the code, `x * torch.rsqrt((x * x).sum() + 1e-6)`: `e` is the 32-bit number for `10 ^ -6`, `s` the sum of the squares, `t` the argument of the inverse root, and `u` the result. -/
def LibUnit (L : Lib) (x u : ℕ → ℚ) : Prop :=
  ∃ e s t : ℚ, Ieee32 (1 / 10 ^ 6) e ∧ Sum32 (Lim Op32) (products x x) s ∧ Lim Ieee32 (s + e) t ∧ ∀ i, i < 128 → Lim Ieee32 (x i * L.rsqrt t) (u i)

/-- **The lines of the step**, for one value head.  `Q`, `K`, `V`: query, key and value, 16-bit numbers; `a`, `b`: decay number and write number, 16-bit numbers; `S`, `S'`: the state before and behind, 128 rows and
columns; `out`: what is read, in 16 bits.  Between the lines the code keeps the numbers `h`, `g` (decay), `q`, `k` (query and key of length 1), `u` (query divided by the root of 128), `S1` (state behind the decay),
`m` (`kv_mem`: what the state holds for the key), `w` and `δ` (`delta` before and behind the product with the gate). -/
structure StepLines (L : Lib) (Q K V : ℕ → ℚ) (a b : ℚ) (S S' : St) (out : ℕ → ℚ) (h g : ℚ) (q k u : ℕ → ℚ) (S1 : St) (m w δ : ℕ → ℚ) : Prop where
  /-- `a.float() + self.dt_bias`; the stored `dt_bias` is -110 -/
  shift : Lim Ieee32 (a + -110) h
  /-- `g = -self.A_log.float().exp() * F.softplus(...)`; the stored `A_log` is 0 -/
  rate : Lim Ieee32 (-L.exp 0 * L.softplus h) g
  /-- `query = l2norm(query)` -/
  query : LibUnit L Q q
  /-- `key = l2norm(key)` -/
  key : LibUnit L K k
  /-- `query = query / (query.shape[-1] ** 0.5)`; where the library multiplies with a rounded inverse instead, `L.root` is 1 divided by this inverse -/
  root : ∀ i, i < 128 → Lim Ieee32 (q i / L.root) (u i)
  /-- `last_recurrent_state = last_recurrent_state * decay.exp()` -/
  decay : ∀ r c, r < 128 → c < 128 → Lim Ieee32 (S r c * L.exp g) (S1 r c)
  /-- `kv_mem = (last_recurrent_state * k_t).sum(dim=-2)` -/
  mem : ∀ c, c < 128 → Sum32 (Lim Op32) (products (fun r => S1 r c) k) (m c)
  /-- `v_t - kv_mem` -/
  diff : ∀ c, c < 128 → Lim Ieee32 (V c - m c) (w c)
  /-- `delta = (v_t - kv_mem) * beta_t`, with `beta = b.sigmoid()` -/
  gate : ∀ c, c < 128 → Lim Ieee32 (w c * L.sigm b) (δ c)
  /-- `last_recurrent_state = last_recurrent_state + k_t * delta`; the product is rounded first, or goes into the addition as it is -/
  write : ∀ r c, r < 128 → c < 128 → ∃ p, (Lim Ieee32 (k r * δ c) p ∨ p = k r * δ c) ∧ Lim Ieee32 (S1 r c + p) (S' r c)
  /-- `core_attn_out = (last_recurrent_state * q_t).sum(dim=-2)`, then `.to(initial_dtype)`, 16 bits -/
  read : ∀ c, c < 128 → LibRow (products (fun r => S' r c) u) (out c)

/-- **One step of a recurrent layer as the code does it.**  The state before the step holds finite 32-bit numbers, and the lines of the code lead to the state `S'` and to the numbers `out`.

That no entry of the state is infinite or undefined is an assumption for those entries whose value no theorem gives: rows 2 to 127 in the states of the four counters, which are always multiplied with a 0 of the key and of the
query.  All other entries are known at every position of a run. -/
def LibStep (L : Lib) (Q K V : ℕ → ℚ) (a b : ℚ) (S S' : St) (out : ℕ → ℚ) : Prop :=
  (∀ r c, r < 128 → c < 128 → Finite32 (S r c)) ∧ ∃ (h g : ℚ) (q k u : ℕ → ℚ) (S1 : St) (m w δ : ℕ → ℚ), StepLines L Q K V a b S S' out h g q k u S1 m w δ

/-! ### the write -/

/-- **The write is exact.**  An old number `x` between 0 and the new one, a power of two: taking the difference and adding it again gives the new number, although both operations may round.  At the end the sum can lie in
the middle between the new number and its lower neighbour; then the even one counts, and that is the power of two. -/
theorem write_exact {x w s : ℚ} {k : ℤ} (hx : Bits24 x) (h0 : 0 ≤ x) (h1 : x ≤ (2 : ℚ) ^ k) (hw : Ieee32 ((2 : ℚ) ^ k - x) w) (hs : Ieee32 (x + w) s) : s = (2 : ℚ) ^ k := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨u, hu⟩ : ∃ u : ℚ, u = (2 : ℚ) ^ (k - 24) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have e0 : (2 : ℚ) ^ k = 16777216 * u := by rw [hu, zpow_sub₀ two]; norm_num; ring
  have e1 : (2 : ℚ) ^ (k - 1) = 8388608 * u := by rw [hu, zpow_sub₀ two, zpow_sub₀ two]; norm_num; ring
  have done : Bits24 ((2 : ℚ) ^ k - x) → s = (2 : ℚ) ^ k := by
    intro h
    have a := hw.exact h
    rw [a, show x + ((2 : ℚ) ^ k - x) = (2 : ℚ) ^ k by ring] at hs
    exact hs.exact (bits24_pow k)
  rcases lt_trichotomy x ((2 : ℚ) ^ (k - 1)) with h | h | h
  · -- the old number is smaller than half of the new one
    rw [e1] at h
    obtain ⟨q, hq⟩ : ∃ q : ℚ, q = ((2 : ℚ) ^ k - x) / u := ⟨_, rfl⟩
    have vq : (2 : ℚ) ^ k - x = q * u := by rw [hq]; field_simp
    have q1 : (0 : ℚ) ≤ q := by rw [hq]; exact div_nonneg (by linarith) u0.le
    have q2 : q ≤ 16777216 := by rw [hq, div_le_iff₀ u0, ← e0]; linarith
    obtain ⟨c1, _⟩ := near_spec q
    have n1 : (0 : ℤ) ≤ near q := by have := near_mono (x := ((0 : ℤ) : ℚ)) (y := q) (by push_cast; exact q1); rwa [near_int] at this
    have n2 : near q ≤ 16777216 := by have := near_mono (x := q) (y := ((16777216 : ℤ) : ℚ)) (by push_cast; exact q2); rwa [near_int] at this
    have b1 := hw.near (near q * u) ⟨near q, k - 24, by rw [abs_of_nonneg n1]; norm_num; exact n2, by rw [hu]⟩
    have b2 : |(near q : ℚ) * u - ((2 : ℚ) ^ k - x)| ≤ u / 2 := by
      rw [vq, ← sub_mul, abs_mul, abs_of_pos u0, abs_sub_comm]; nlinarith
    obtain ⟨d1, d2⟩ := abs_le.mp (b1.trans b2)
    have b3 := hs.near ((2 : ℚ) ^ k) (bits24_pow k)
    by_cases hne : s = (2 : ℚ) ^ k
    · exact hne
    · exfalso
      have r : |(2 : ℚ) ^ k - (x + w)| ≤ u / 2 := by rw [abs_le]; constructor <;> linarith
      obtain ⟨f1, f2⟩ := abs_le.mp (b3.trans r)
      -- the only other number in reach is the lower neighbour
      have low : s ≤ (2 : ℚ) ^ k - u := by
        by_contra hc
        exact hne (bits24_gap hs.bits (by rw [← hu]; linarith) (by rw [← hu]; linarith))
      have t1 : x + w = (2 : ℚ) ^ k - u / 2 := by linarith
      have t2 : s = (2 : ℚ) ^ k - u := by linarith
      rcases hs.even _ (bits24_pow k) (by rw [t1, t2, show (2 : ℚ) ^ k - ((2 : ℚ) ^ k - u / 2) = u / 2 by ring, show (2 : ℚ) ^ k - u - ((2 : ℚ) ^ k - u / 2) = -(u / 2) by ring, abs_neg]) with h' | ⟨m, j, hm, h'⟩
      · exact hne h'.symm
      · have sp : 0 < s := by rw [t2, e0]; linarith
        obtain ⟨n, hn⟩ := multiple_above (e := k - 1) (p := 23) hm (by rw [← h', abs_of_pos sp, t2, e0, e1]; linarith)
        rw [show k - 1 - ((23 : ℕ) : ℤ) + 1 = (k - 24) + 1 by push_cast; ring, zpow_add₀ two, ← hu, ← h', t2, e0] at hn
        have : ((16777215 : ℤ) : ℚ) = ((n * 2 : ℤ) : ℚ) := by
          have h : ((16777215 : ℤ) : ℚ) * u = ((n * 2 : ℤ) : ℚ) * u := by push_cast; linarith
          exact mul_right_cancel₀ (ne_of_gt u0) h
        have : (16777215 : ℤ) = n * 2 := by exact_mod_cast this
        omega
  · refine done ?_
    rw [h, e0, e1]
    exact ⟨8388608, k - 24, by norm_num, by rw [hu]; push_cast; ring⟩
  · refine done ?_
    have x0 : 0 < x := (show (0 : ℚ) < (2 : ℚ) ^ (k - 1) by positivity).trans h
    obtain ⟨m, j, hm, rfl⟩ := hx
    obtain ⟨n, hn⟩ := multiple_above (e := k - 1) (p := 24) hm (by rw [abs_of_pos x0]; exact h)
    rw [show k - 1 - ((24 : ℕ) : ℤ) + 1 = k - 24 by push_cast; ring, ← hu] at hn
    rw [hn] at h h1 ⊢
    rw [e1] at h
    rw [e0] at h1 ⊢
    have n1 : (8388608 : ℤ) < n := by
      have : ((8388608 : ℤ) : ℚ) * u < n * u := by push_cast; exact h
      exact_mod_cast lt_of_mul_lt_mul_right this u0.le
    have n2 : n ≤ 16777216 := by
      have : (n : ℚ) * u ≤ ((16777216 : ℤ) : ℚ) * u := by push_cast; exact h1
      exact_mod_cast le_of_mul_le_mul_right this u0
    exact ⟨16777216 - n, k - 24, by rw [abs_of_nonneg (by omega)]; norm_num; omega, by rw [hu]; push_cast; ring⟩

/-! ### sums of products with one or two rows that count -/

theorem products_sum (x y : ℕ → ℚ) : (products x y).sum = ∑ i ∈ Finset.range 128, x i * y i := by
  unfold products
  generalize 128 = n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem products_abs (x y : ℕ → ℚ) : ((products x y).map abs).sum = ∑ i ∈ Finset.range 128, |x i * y i| := by
  unfold products
  rw [List.map_map]
  generalize 128 = n
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem products_mem {x y : ℕ → ℚ} {t : ℚ} (h : t ∈ products x y) : ∃ i, i < 128 ∧ t = x i * y i := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, rfl⟩

/-- only the rows in `R` have products that are not 0 -/
theorem products_nz {x y : ℕ → ℚ} (R : Finset ℕ) (h : ∀ i, i < 128 → i ∉ R → x i * y i = 0) : nz (products x y) ≤ R.card := by
  unfold nz products
  rw [List.filter_map, List.length_map]
  have nd : ((List.range 128).filter ((fun t => decide (t ≠ 0)) ∘ fun i => x i * y i)).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd]
  refine Finset.card_le_card fun i hi => ?_
  rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hi
  obtain ⟨h1, h2⟩ := hi
  by_contra hc
  have := h i h1 hc
  simp only [Function.comp_apply, this] at h2
  simp at h2

theorem one_row {f : ℕ → ℚ} {r : ℕ} (hr : r < 128) (h : ∀ i, i < 128 → i ≠ r → f i = 0) : ∑ i ∈ Finset.range 128, f i = f r :=
  Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr) fun i hi hne => h i (Finset.mem_range.mp hi) hne
theorem two_rows {f : ℕ → ℚ} {r r' : ℕ} (hr : r < 128) (hr' : r' < 128) (hne : r ≠ r') (h : ∀ i, i < 128 → i ≠ r → i ≠ r' → f i = 0) :
    ∑ i ∈ Finset.range 128, f i = f r + f r' :=
  Finset.sum_eq_add_of_mem r r' (Finset.mem_range.mpr hr) (Finset.mem_range.mpr hr') hne fun i hi hn => h i (Finset.mem_range.mp hi) hn.1 hn.2

theorem products_nz_le (x y : ℕ → ℚ) : nz (products x y) ≤ 128 := by
  unfold nz; refine (List.length_filter_le _ _).trans ?_
  unfold products; rw [List.length_map, List.length_range]

/-- In the sums of the step that matter the products have one sign, and each is 0 or not near the lower end of the range; so the limits of the format play no role in them. -/
theorem sum_free {x y : ℕ → ℚ} {s : ℚ} (hs : Sum32 (Lim Op32) (products x y) s) (h0 : (∀ i, i < 128 → 0 ≤ x i * y i) ∨ ∀ i, i < 128 → x i * y i ≤ 0)
    (h1 : ∀ i, i < 128 → x i * y i = 0 ∨ 3 / 2 ^ 127 ≤ |x i * y i|) (h2 : ∑ i ∈ Finset.range 128, |x i * y i| ≤ 2 ^ 126) : Sum32 Op32 (products x y) s := by
  refine hs.unlimit (h0.imp (fun h t ht => ?_) fun h t ht => ?_) (fun t ht => ?_) (by rw [products_abs]; exact h2) ((products_nz_le x y).trans (by norm_num))
  · obtain ⟨i, hi, rfl⟩ := products_mem ht; exact h i hi
  · obtain ⟨i, hi, rfl⟩ := products_mem ht; exact h i hi
  · obtain ⟨i, hi, rfl⟩ := products_mem ht; exact h1 i hi

/-- the same where only one row has a product that is not 0 -/
theorem sum_free_one {x y : ℕ → ℚ} {s : ℚ} (hs : Sum32 (Lim Op32) (products x y) s) {r : ℕ} (hr : r < 128) (h : ∀ i, i < 128 → i ≠ r → x i * y i = 0)
    (h1 : x r * y r = 0 ∨ 3 / 2 ^ 127 ≤ |x r * y r|) (h2 : |x r * y r| ≤ 2 ^ 126) : Sum32 Op32 (products x y) s := by
  refine sum_free hs ?_ (fun i hi => ?_) (by rw [one_row (f := fun i => |x i * y i|) hr fun i hi hne => by simp only [h i hi hne, abs_zero]]; exact h2)
  · rcases le_total 0 (x r * y r) with h0 | h0
    · left; intro i hi
      by_cases hir : i = r
      · rw [hir]; exact h0
      · rw [h i hi hir]
    · right; intro i hi
      by_cases hir : i = r
      · rw [hir]; exact h0
      · rw [h i hi hir]
  · by_cases hir : i = r
    · rw [hir]; exact h1
    · exact Or.inl (h i hi hir)

/-- products that are all 0 -/
theorem sum_none {x y : ℕ → ℚ} {s : ℚ} (hs : Sum32 (Lim Op32) (products x y) s) (h : ∀ i, i < 128 → x i * y i = 0) : s = 0 := by
  have z : ∀ t ∈ products x y, t = 0 := fun t ht => by obtain ⟨i, hi, rfl⟩ := products_mem ht; exact h i hi
  have := (sum_free_one hs (r := 0) (by norm_num) (fun i hi _ => h i hi) (Or.inl (h 0 (by norm_num))) (by rw [h 0 (by norm_num)]; norm_num)).close op32_rounds
  rw [(sizes_zero z).1, (sizes_zero z).2, mul_zero, sub_zero] at this
  exact abs_nonpos_iff.mp this

/-- one product that is not 0, and it has 24 bits: the sum is this product -/
theorem sum_one {x y : ℕ → ℚ} {s : ℚ} (hs : Sum32 Op32 (products x y) s) {r : ℕ} (hr : r < 128) (h : ∀ i, i < 128 → i ≠ r → x i * y i = 0) (hb : Bits24 (x r * y r)) : s = x r * y r := by
  have e1 : (products x y).sum = x r * y r := by rw [products_sum]; exact one_row hr h
  have e2 : ((products x y).map abs).sum = |x r * y r| := by
    rw [products_abs]; exact one_row (f := fun i => |x i * y i|) hr fun i hi hne => by simp only [h i hi hne, abs_zero]
  rw [← e1]
  obtain ⟨z, e, hz, he⟩ := hb
  refine hs.whole op32_rounds (e := e) (fun t ht => ?_) ?_
  · obtain ⟨i, hi, rfl⟩ := products_mem ht
    by_cases hir : i = r
    · subst hir; exact ⟨z, he⟩
    · rw [h i hi hir]; exact ⟨0, by simp⟩
  · rw [e2, he, abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ e by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (by positivity)

/-- at most two products that are not 0: each may be rounded, and then their sum -/
theorem sum_close {x y : ℕ → ℚ} {s : ℚ} (hs : Sum32 Op32 (products x y) s) {r r' : ℕ} (h : ∀ i, i < 128 → i ≠ r → i ≠ r' → x i * y i = 0) :
    |s - (products x y).sum| ≤ ((1 + 1 / 2 ^ 23) ^ 2 - 1) * ((products x y).map abs).sum := by
  have n : nz (products x y) ≤ 2 := (products_nz {r, r'} fun i hi hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact h i hi hm.1 hm.2).trans Finset.card_le_two
  refine (hs.close op32_rounds).trans (mul_le_mul_of_nonneg_right ?_ (sizes_nonneg _))
  exact sub_le_sub_right (pow_le_pow_right₀ (by norm_num) n) 1

/-! ### the length of keys and queries -/

section
variable {L : Lib} {x u : ℕ → ℚ}

/-- where the vector is 0 the result is 0 -/
theorem LibUnit.off (h : LibUnit L x u) {i : ℕ} (hi : i < 128) (h0 : x i = 0) : u i = 0 := by
  obtain ⟨e, s, t, _, _, _, hu⟩ := h
  have := hu i hi
  rw [h0, zero_mul] at this
  exact this.none

/-- A sum of squares `2 ^ k` of at least 16384: adding the small number does not change it, because the next 32-bit number is too far away. -/
theorem root_arg {e t : ℚ} {k : ℤ} (hk : 14 ≤ k) (hk' : k ≤ 20) (he : Ieee32 (1 / 10 ^ 6) e) (ht : Lim Ieee32 ((2 : ℚ) ^ k + e) t) : t = (2 : ℚ) ^ k := by
  obtain ⟨e1, e2⟩ := abs_le.mp he.close
  rw [abs_of_pos (by norm_num)] at e1 e2
  have e3 : 0 < e := by norm_num at e1 ⊢; linarith
  have e4 : e ≤ 1 / 2 ^ 19 := by norm_num at e2 ⊢; linarith
  have ht := ht.inside (by
    have a1 : (2 : ℚ) ^ (14 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk
    have a2 : (2 : ℚ) ^ k ≤ 2 ^ (20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk'
    norm_num at a1 a2
    refine inRange_mid ?_ ?_ <;> rw [abs_of_pos (by linarith)] <;> norm_num at e4 ⊢ <;> linarith)
  have n := ht.near _ (bits24_pow k)
  rw [show (2 : ℚ) ^ k - ((2 : ℚ) ^ k + e) = -e by ring, abs_neg, abs_of_pos e3] at n
  obtain ⟨n1, n2⟩ := abs_le.mp n
  have p : (1 : ℚ) / 2 ^ 10 ≤ (2 : ℚ) ^ (k - 24) := by
    have : (2 : ℚ) ^ (-10 : ℤ) ≤ (2 : ℚ) ^ (k - 24) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine le_trans (le_of_eq ?_) this
    norm_num
  norm_num at e4 p
  exact bits24_gap ht.bits (by linarith) (by linarith)

/-- **A vector with the number 128 in one place** has the length 128, and is divided by exactly this number. -/
theorem LibUnit.one (h : LibUnit L x u) {r : ℕ} (hr : r < 128) (hx : ∀ i, i < 128 → x i = if i = r then 128 else 0) : u r = 1 := by
  obtain ⟨e, s, t, he, hs, ht, hu⟩ := h
  have xr : x r = 128 := by rw [hx r hr, ite_eq_left rfl]
  have sq : x r * x r = (2 : ℚ) ^ (14 : ℤ) := by rw [xr]; norm_num
  have off : ∀ i, i < 128 → i ≠ r → x i * x i = 0 := fun i hi hne => by rw [hx i hi, ite_eq_right hne, zero_mul]
  have s1 := sum_one (sum_free_one hs hr off (Or.inr (by rw [sq]; norm_num)) (by rw [sq]; norm_num)) hr off (by rw [sq]; exact bits24_pow 14)
  rw [s1, sq] at ht
  have t1 := root_arg (by norm_num) (by norm_num) he ht
  have := hu r hr
  rw [xr, t1, show (2 : ℚ) ^ (14 : ℤ) = 16384 by norm_num, L.rsqrt_one, show (128 : ℚ) * (1 / 128) = (2 : ℚ) ^ (0 : ℤ) by norm_num] at this
  rw [this.exact (inRange_mid (by norm_num) (by norm_num)) (bits24_pow 0)]; norm_num

/-- **A vector with the number 128 in two places**: both become 128 times the inverse root of 32768. -/
theorem LibUnit.two (h : LibUnit L x u) {r r' : ℕ} (hr : r < 128) (hr' : r' < 128) (hne : r ≠ r') (hx : ∀ i, i < 128 → x i = if i = r ∨ i = r' then 128 else 0) :
    u r = 128 * L.rsqrt 32768 ∧ u r' = 128 * L.rsqrt 32768 := by
  obtain ⟨e, s, t, he, hs, ht, hu⟩ := h
  have xr : x r = 128 := by rw [hx r hr, ite_eq_left (Or.inl rfl)]
  have xr' : x r' = 128 := by rw [hx r' hr', ite_eq_left (Or.inr rfl)]
  have off : ∀ i, i < 128 → i ≠ r → i ≠ r' → x i = 0 := fun i hi h1 h2 => by rw [hx i hi, ite_eq_right (by tauto)]
  have e1 : (products x x).sum = (2 : ℚ) ^ (15 : ℤ) := by
    rw [products_sum, two_rows (f := fun i => x i * x i) hr hr' hne fun i hi h1 h2 => by simp only [off i hi h1 h2, zero_mul]]
    simp only [xr, xr']; norm_num
  have e2 : ((products x x).map abs).sum = (2 : ℚ) ^ (15 : ℤ) := by
    rw [products_abs, two_rows (f := fun i => |x i * x i|) hr hr' hne fun i hi h1 h2 => by simp only [off i hi h1 h2, zero_mul, abs_zero]]
    simp only [xr, xr']; norm_num [abs_of_pos]
  have s1 : s = (2 : ℚ) ^ (15 : ℤ) := by
    rw [← e1]
    refine hs.exactL op32_rounds ⟨14, fun t ht => ?_, by rw [e2]; norm_num, by norm_num, by rw [e2]; norm_num⟩
    obtain ⟨i, hi, rfl⟩ := products_mem ht
    rw [hx i hi]
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by simp⟩
  rw [s1] at ht
  have t1 := root_arg (by norm_num) (by norm_num) he ht
  have w : Bits24 (128 * L.rsqrt 32768) := by
    have := (L.bits 32768).1.scale 7
    rwa [show (2 : ℚ) ^ (7 : ℤ) = 128 by norm_num] at this
  have a := hu r hr
  have b := hu r' hr'
  rw [xr, t1, show (2 : ℚ) ^ (15 : ℤ) = 32768 by norm_num] at a
  rw [xr', t1, show (2 : ℚ) ^ (15 : ℤ) = 32768 by norm_num] at b
  have i : InRange (128 * L.rsqrt 32768) := by
    obtain ⟨v0, v1⟩ := L.rsqrt_close 32768 (by norm_num)
    obtain ⟨z1, z2⟩ := abs_le.mp v1
    norm_num at z1 z2
    have l1 : 1 / 200 ≤ L.rsqrt 32768 := by
      by_contra hc
      have := pow_le_pow_left₀ v0.le (not_le.mp hc).le 2
      norm_num at this; linarith
    have l2 : L.rsqrt 32768 ≤ 2 := by
      by_contra hc
      have := pow_le_pow_left₀ (by norm_num) (not_le.mp hc).le 2
      norm_num at this; linarith
    refine inRange_mid ?_ ?_ <;> rw [abs_of_pos (by positivity)] <;> norm_num <;> linarith
  exact ⟨a.exact i w, b.exact i w⟩

end

/-! ### the state -/

section
variable {L : Lib} {Q K V : ℕ → ℚ} {a b : ℚ} {S S' : St} {out : ℕ → ℚ} {h g : ℚ} {q k u : ℕ → ℚ} {S1 : St} {m w δ : ℕ → ℚ}

/-- the factor of the decay for the three decay numbers: 1, about a half, 0 -/
theorem StepLines.factor (l : StepLines L Q K V a b S S' out h g q k u S1 m w δ) :
    (a = 0 → L.exp g = 1) ∧ (a = 110 → |L.exp g - 1 / 2| ≤ 1 / 2 ^ 23) ∧ (a = 238 → L.exp g = 0) := by
  have small : ∀ z : ℤ, |z| ≤ 2 ^ 24 → a + -110 = z → h = z := fun z hz e => by
    have := l.shift; rw [e] at this
    refine this.exact ?_ (bits24_int hz)
    rcases eq_or_ne z 0 with rfl | h0
    · left; simp
    · have a : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs h0
      have b : |(z : ℚ)| ≤ 2 ^ 24 := by exact_mod_cast hz
      exact inRange_mid (le_trans (by norm_num) a) (b.trans (by norm_num))
  have rate := l.rate
  rw [L.decay_keep.2, neg_one_mul] at rate
  refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_⟩
  · have h1 := small (-110) (by norm_num) (by rw [ha]; norm_num)
    push_cast at h1
    rw [h1, L.decay_keep.1, neg_zero] at rate
    rw [rate.none, L.decay_keep.2]
  · have h1 := small 0 (by norm_num) (by rw [ha]; norm_num)
    push_cast at h1
    rw [h1] at rate
    rw [rate.exact L.plus_range.1.neg (L.bits 0).2.1.neg]; exact L.decay_half
  · have h1 := small 128 (by norm_num) (by rw [ha]; norm_num)
    push_cast at h1
    rw [h1] at rate
    rw [rate.exact L.plus_range.2.neg (L.bits 128).2.1.neg]; exact L.decay_clear

/-- **The state behind the decay**, for an entry well inside the range: a 32-bit number in range again, the same as before, about a half of it, or 0. -/
theorem StepLines.faded (l : StepLines L Q K V a b S S' out h g q k u S1 m w δ) {r c : ℕ} (hr : r < 128) (hc : c < 128) (hS : Bits24 (S r c)) (hi : WellIn (S r c)) (ha : a = 0 ∨ a = 110 ∨ a = 238) :
    Bits24 (S1 r c) ∧ (S1 r c = 0 ∨ 1 / 2 ^ 123 ≤ |S1 r c| ∧ |S1 r c| ≤ 2 ^ 122) ∧
      (a = 0 → S1 r c = S r c) ∧ (a = 110 → |S1 r c - S r c / 2| ≤ |S r c| / 2 ^ 21) ∧ (a = 238 → S1 r c = 0) := by
  obtain ⟨f0, f1, f2⟩ := l.factor
  have d := l.decay r c hr hc
  rcases ha with ha | ha | ha
  · rw [f0 ha, mul_one] at d
    have e := d.exact hi.inRange hS
    rw [e]
    exact ⟨hS, hi.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩, fun _ => rfl, fun h => by rw [ha] at h; norm_num at h, fun h => by rw [ha] at h; norm_num at h⟩
  · have e1 := f1 ha
    obtain ⟨p, hp⟩ : ∃ p, p = L.exp g := ⟨_, rfl⟩
    rw [← hp] at e1 d
    have s0 := abs_nonneg (S r c)
    obtain ⟨x1, x2⟩ := abs_le.mp e1
    norm_num at x1 x2
    have p0 : 0 < p := by linarith
    have p1 : |p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have i : InRange (S r c * p) := by
      rcases hi with h | ⟨h1, h2⟩
      · left; rw [h, zero_mul]
      · right
        rw [abs_mul, abs_of_pos p0]
        constructor
        · calc (1 : ℚ) / 2 ^ 126 ≤ 1 / 2 ^ 121 * (1 / 4) := by norm_num
            _ ≤ |S r c| * p := mul_le_mul h1 (by linarith) (by norm_num) s0
        · calc |S r c| * p ≤ 2 ^ 121 * 1 := mul_le_mul h2 (by linarith) p0.le (by norm_num)
            _ ≤ 2 ^ 127 := by norm_num
    have d := d.inside i
    have e2 := d.close
    rw [abs_mul] at e2
    have e3 : |S r c * p - S r c / 2| ≤ |S r c| / 2 ^ 23 := by
      rw [show S r c * p - S r c / 2 = S r c * (p - 1 / 2) by ring, abs_mul]
      have := mul_le_mul_of_nonneg_left e1 s0
      linarith
    have e4 : |S r c| * |p| ≤ |S r c| := by have := mul_le_mul_of_nonneg_left p1 s0; linarith
    have e5 := abs_add_le (S1 r c - S r c * p) (S r c * p - S r c / 2)
    rw [show S1 r c - S r c * p + (S r c * p - S r c / 2) = S1 r c - S r c / 2 by ring] at e5
    have half : |S1 r c - S r c / 2| ≤ |S r c| / 2 ^ 21 := by
      norm_num at e2 e3 ⊢
      linarith
    refine ⟨d.bits, ?_, fun h => by rw [ha] at h; norm_num at h, fun _ => half, fun h => by rw [ha] at h; norm_num at h⟩
    have h2 : |S r c / 2| = |S r c| / 2 := by rw [abs_div, abs_of_pos (show (0 : ℚ) < 2 by norm_num)]
    rcases hi with hz | ⟨h3, h4⟩
    · left; rw [hz, zero_div, sub_zero, abs_zero, zero_div] at half; exact abs_nonpos_iff.mp half
    · right
      have a1 : |S r c / 2| ≤ |S1 r c| + |S1 r c - S r c / 2| := by have := abs_sub (S1 r c) (S1 r c - S r c / 2); rwa [sub_sub_cancel] at this
      have a2 : |S1 r c| ≤ |S1 r c - S r c / 2| + |S r c / 2| := by simpa using abs_add_le (S1 r c - S r c / 2) (S r c / 2)
      rw [h2] at a1 a2
      norm_num at h3 h4 half ⊢; constructor <;> linarith
  · rw [f2 ha, mul_zero] at d
    rw [d.none]
    exact ⟨bits24_zero, Or.inl rfl, fun h => by rw [ha] at h; norm_num at h, fun h => by rw [ha] at h; norm_num at h, fun _ => rfl⟩

/-- the state behind the decay, for a small entry -/
theorem StepLines.faded_low (l : StepLines L Q K V a b S S' out h g q k u S1 m w δ) {r c : ℕ} (hr : r < 128) (hc : c < 128) (hS : Bits24 (S r c)) (h0 : -(1 / 2 ^ 126) ≤ S r c) (h1 : S r c ≤ 1) :
    (a = 0 → Low (S r c) (S1 r c)) ∧ (a = 110 → Low (S r c / 2 * (1 + 1 / 2 ^ 20)) (S1 r c)) ∧ (a = 238 → S1 r c = 0) ∧ (a = 0 ∨ a = 110 ∨ a = 238 → 1 / 2 ^ 126 < S1 r c → Bits24 (S1 r c)) := by
  obtain ⟨f0, f1, f2⟩ := l.factor
  have d := l.decay r c hr hc
  have keep : a = 0 → Low (S r c) (S1 r c) ∧ (1 / 2 ^ 126 < S1 r c → Bits24 (S1 r c)) := fun ha => by
    rw [f0 ha, mul_one] at d
    refine ⟨d.low_same (low_self h0) (fun _ => hS) (h1.trans (by norm_num)), fun h2 => ?_⟩
    exact (d.low (β := S r c * (1 + 1 / 2 ^ 24)) h0 le_rfl (h1.trans (by norm_num))).2 h2
  have half : a = 110 → Low (S r c / 2 * (1 + 1 / 2 ^ 20)) (S1 r c) ∧ (1 / 2 ^ 126 < S1 r c → Bits24 (S1 r c)) := fun ha => by
    have e1 := f1 ha
    obtain ⟨p, hp⟩ : ∃ p, p = L.exp g := ⟨_, rfl⟩
    rw [← hp] at e1 d
    obtain ⟨x1, x2⟩ := abs_le.mp e1
    norm_num at x1 x2
    have p0 : 0 < p := by linarith
    rcases le_total 0 (S r c) with hs | hs
    · have b1 : S r c * p ≤ S r c * (4194305 / 8388608) := mul_le_mul_of_nonneg_left x2 hs
      have b0 : 0 ≤ S r c * p := mul_nonneg hs p0.le
      exact d.low (le_trans (by norm_num) b0) (by norm_num at b1 ⊢; linarith) (by norm_num at b1 ⊢; linarith)
    · have b0 : S r c * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs p0.le
      have b1 : S r c ≤ S r c * p := by
        have := mul_le_mul_of_nonneg_left (show p ≤ 1 by linarith) (neg_nonneg.mpr hs)
        linarith
      obtain ⟨u1, u2⟩ := abs_le.mp (d.below (by rw [abs_le]; constructor <;> linarith [show (0 : ℚ) < 1 / 2 ^ 126 by positivity]))
      exact ⟨⟨u1, u2.trans (le_max_right _ _)⟩, fun h => absurd u2 (not_le.mpr h)⟩
  have off : a = 238 → S1 r c = 0 := fun ha => by rw [f2 ha, mul_zero] at d; exact d.none
  refine ⟨fun h => (keep h).1, fun h => (half h).1, off, fun h h2 => ?_⟩
  rcases h with h | h | h
  · exact (keep h).2 h2
  · exact (half h).2 h2
  · rw [off h]; exact bits24_zero

/-- a row that gets nothing, for a small entry -/
theorem StepLines.kept_low (l : StepLines L Q K V a b S S' out h g q k u S1 m w δ) {r c : ℕ} (hr : r < 128) (hc : c < 128) (h0 : k r = 0 ∨ δ c = 0) {β : ℚ} (hb : β ≤ 2 ^ 126) (h1 : Low β (S1 r c))
    (h2 : 1 / 2 ^ 126 < S1 r c → Bits24 (S1 r c)) : Low β (S' r c) := by
  obtain ⟨p, hp, hs⟩ := l.write r c hr hc
  have z : k r * δ c = 0 := by rcases h0 with h0 | h0 <;> rw [h0] <;> simp
  have p0 : p = 0 := by
    rcases hp with hp | hp
    · rw [z] at hp; exact hp.none
    · rw [hp, z]
  rw [p0, add_zero] at hs
  exact hs.low_same h1 h2 hb

/-- a row that gets nothing keeps the number that the decay has left -/
theorem StepLines.kept (l : StepLines L Q K V a b S S' out h g q k u S1 m w δ) {r c : ℕ} (hr : r < 128) (hc : c < 128) (h0 : k r = 0 ∨ δ c = 0) (b1 : Bits24 (S1 r c)) (i1 : InRange (S1 r c)) :
    S' r c = S1 r c := by
  obtain ⟨p, hp, hs⟩ := l.write r c hr hc
  have z : k r * δ c = 0 := by rcases h0 with h0 | h0 <;> rw [h0] <;> simp
  have p0 : p = 0 := by
    rcases hp with hp | hp
    · rw [z] at hp; exact hp.none
    · rw [hp, z]
  rw [p0, add_zero] at hs
  exact hs.exact i1 b1

/-- the chosen row: the difference to the new number is added to the old one -/
theorem StepLines.taken (l : StepLines L Q K V a b S S' out h g q k u S1 m w δ) (hb : 128 ≤ b) {r c : ℕ} (hr : r < 128) (hc : c < 128) (hK : ∀ i, i < 128 → K i = if i = r then 128 else 0)
    (b1 : Bits24 (S1 r c)) (i1 : S1 r c = 0 ∨ 1 / 2 ^ 123 ≤ |S1 r c| ∧ |S1 r c| ≤ 2 ^ 122) (i2 : InRange (V c - S1 r c))
    (i3 : ∀ w, Ieee32 (V c - S1 r c) w → InRange w ∧ InRange (S1 r c + w)) : Ieee32 (V c - S1 r c) (w c) ∧ Ieee32 (S1 r c + w c) (S' r c) := by
  have k1 : k r = 1 := l.key.one hr hK
  have k0 : ∀ i, i < 128 → i ≠ r → S1 i c * k i = 0 := fun i hi hne => by rw [l.key.off hi (by rw [hK i hi, ite_eq_right hne]), mul_zero]
  have m1 : m c = S1 r c := by
    have e : S1 r c * k r = S1 r c := by rw [k1, mul_one]
    have := sum_one (sum_free_one (l.mem c hc) hr k0 (by rw [e]; exact i1.imp id fun h => le_trans (by norm_num) h.1)
      (by rw [e]; rcases i1 with h | h
          · rw [h]; norm_num
          · exact h.2.trans (by norm_num))) hr k0 (by rw [e]; exact b1)
    rw [this, e]
  have d := l.diff c hc
  rw [m1] at d
  have d := d.inside i2
  obtain ⟨i4, i5⟩ := i3 _ d
  have e := l.gate c hc
  rw [L.sigm_one b hb, mul_one] at e
  have δw := e.exact i4 d.bits
  obtain ⟨p, hp, hs⟩ := l.write r c hr hc
  rw [k1, one_mul, δw] at hp
  have pw : p = w c := by
    rcases hp with hp | hp
    · exact hp.exact i4 d.bits
    · exact hp
  rw [pw] at hs
  exact ⟨d, hs.inside i5⟩

end

/-- the difference between a power of two and a smaller 32-bit number, and what is made of it, stay in range -/
theorem write_range {x : ℚ} {k : ℤ} (hx : Bits24 x) (h0 : 0 ≤ x) (h1 : x ≤ (2 : ℚ) ^ k) (k1 : 0 ≤ k) (k2 : k ≤ 24) :
    InRange ((2 : ℚ) ^ k - x) ∧ ∀ w, Ieee32 ((2 : ℚ) ^ k - x) w → InRange w ∧ InRange (x + w) := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have a1 : (1 : ℚ) ≤ 2 ^ k := by have := zpow_le_zpow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) k1; rwa [zpow_zero] at this
  have a2 : (2 : ℚ) ^ k ≤ 2 ^ (24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) k2
  norm_num at a2
  rcases eq_or_lt_of_le h1 with e | h
  · rw [e, sub_self]
    refine ⟨inRange_zero, fun w hw => ?_⟩
    rw [hw.zero, add_zero]
    exact ⟨inRange_zero, inRange_mid (by rw [abs_of_pos (by linarith)]; norm_num; linarith) (by rw [abs_of_pos (by linarith)]; norm_num; linarith)⟩
  · -- the next smaller 32-bit number is a good deal smaller
    have gap : (2 : ℚ) ^ (k - 24) ≤ 2 ^ k - x := by
      by_contra hc
      have p : (0 : ℚ) < 2 ^ (k - 24) := by positivity
      exact absurd (bits24_gap hx (by linarith [not_le.mp hc]) (by linarith)) (ne_of_lt h)
    have a3 : (2 : ℚ) ^ (-24 : ℤ) ≤ 2 ^ (k - 24) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    obtain ⟨d, hd⟩ : ∃ d : ℚ, d = (2 : ℚ) ^ k - x := ⟨_, rfl⟩
    rw [← hd] at gap ⊢
    have d1 : 1 / 2 ^ 24 ≤ d := by norm_num at a3 ⊢; linarith
    have d2 : d ≤ 2 ^ 24 := by norm_num; linarith
    norm_num at d1 d2
    refine ⟨inRange_mid (by rw [abs_of_pos (by linarith)]; norm_num; linarith) (by rw [abs_of_pos (by linarith)]; norm_num; linarith), fun w hw => ?_⟩
    have c := hw.close
    rw [abs_of_pos (show (0 : ℚ) < d by linarith)] at c
    obtain ⟨c1, c2⟩ := abs_le.mp c
    norm_num at c1 c2
    constructor <;> refine inRange_mid ?_ ?_ <;> rw [abs_of_pos (by linarith)] <;> norm_num <;> linarith

section
variable {L : Lib} {Q K V : ℕ → ℚ} {a b : ℚ} {S S' : St} {out : ℕ → ℚ}

/-- **The rule for the state follows from the lines of the code.** -/
theorem LibStep.state (H : LibStep L Q K V a b S S' out) : StateRule K V a b S S' := by
  obtain ⟨hS, h, g, q, k, u, S1, m, w, δ, l⟩ := H
  -- a row that is not chosen gets nothing
  have not : ∀ r c, r < 128 → c < 128 → (b ≤ -128 ∨ (∀ i, i < 128 → K i = 0) ∨ (∃ r0, r0 < 128 ∧ r ≠ r0 ∧ ∀ i, i < 128 → K i = if i = r0 then 128 else 0)) → k r = 0 ∨ δ c = 0 := by
    intro r c hr hc why
    rcases why with why | why | ⟨r0, _, hne, why⟩
    · right
      have := l.gate c hc
      rw [L.sigm_zero b why, mul_zero] at this
      exact this.none
    · exact Or.inl (l.key.off hr (why r hr))
    · exact Or.inl (l.key.off hr (by rw [why r hr, ite_eq_right hne]))
  refine ⟨fun r c hr hc hi why => ?_, fun r c hr hc hi hb hK ha h0 hV => ?_, fun r c hr hc h0 h1 why => ?_, fun r c hr hc hb hK ha hV => ?_⟩
  · have z := not r c hr hc why
    have e : (a = 0 ∨ a = 110 ∨ a = 238) → S' r c = S1 r c := fun ha => by
      obtain ⟨b1, i1, _⟩ := l.faded hr hc (hS r c hr hc).1 hi ha
      exact l.kept hr hc z b1 (i1.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩)
    have f := fun ha => (l.faded hr hc (hS r c hr hc).1 hi ha).2.2
    exact ⟨fun ha => by rw [e (Or.inl ha)]; exact (f (Or.inl ha)).1 ha, fun ha => by rw [e (Or.inr (Or.inl ha))]; exact (f (Or.inr (Or.inl ha))).2.1 ha,
      fun ha => by rw [e (Or.inr (Or.inr ha))]; exact (f (Or.inr (Or.inr ha))).2.2 ha⟩
  · obtain ⟨b1, i1, f0, f1, f2⟩ := l.faded hr hc (hS r c hr hc).1 hi ha
    have r1 : InRange (S1 r c) := i1.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩
    -- the old number lies between 0 and what it was before the decay
    have old : 0 ≤ S1 r c ∧ S1 r c ≤ S r c := by
      rcases ha with ha | ha | ha
      · rw [f0 ha]; exact ⟨h0, le_rfl⟩
      · have := f1 ha
        rw [abs_of_nonneg h0] at this
        obtain ⟨x1, x2⟩ := abs_le.mp this
        norm_num at x1 x2
        constructor <;> linarith
      · rw [f2 ha]; exact ⟨le_rfl, h0⟩
    have power : ∀ n : ℤ, 0 ≤ n → n ≤ 24 → V c = (2 : ℚ) ^ n → S r c ≤ V c → S' r c = V c := by
      intro n n0 n1 hn hle
      rw [hn] at hle
      have h1 := old.2.trans hle
      obtain ⟨t1, t2⟩ := write_range b1 old.1 h1 n0 n1
      obtain ⟨d, e⟩ := l.taken hb hr hc hK b1 i1 (by rw [hn]; exact t1) (by rw [hn]; exact t2)
      rw [hn] at d ⊢
      exact write_exact b1 old.1 h1 d e
    rcases hV with hV | ⟨hV | hV, hle⟩
    · have n : V c - S1 r c = -S1 r c := by rw [hV, zero_sub]
      obtain ⟨d, e⟩ := l.taken hb hr hc hK b1 i1 (by rw [n]; exact r1.neg) fun w hw => by
        rw [n] at hw
        rw [hw.exact b1.neg, add_neg_cancel]; exact ⟨r1.neg, inRange_zero⟩
      rw [n] at d
      rw [d.exact b1.neg, add_neg_cancel] at e
      rw [e.zero, hV]
    · exact power 7 (by norm_num) (by norm_num) (by rw [hV]; norm_num) hle
    · exact power 24 (by norm_num) (by norm_num) (by rw [hV]; norm_num) hle
  · have z := not r c hr hc why
    obtain ⟨d0, d1, d2, db⟩ := l.faded_low hr hc (hS r c hr hc).1 h0 h1
    refine ⟨fun ha => l.kept_low hr hc z (h1.trans (by norm_num)) (d0 ha) (db (Or.inl ha)), fun ha => l.kept_low hr hc z (by norm_num; linarith) (d1 ha) (db (Or.inr (Or.inl ha))), fun ha => ?_⟩
    rw [l.kept hr hc z (by rw [d2 ha]; exact bits24_zero) (by rw [d2 ha]; exact inRange_zero), d2 ha]
  · have s0 : S1 r c = 0 := by
      have d := l.decay r c hr hc
      rw [l.factor.2.2 ha, mul_zero] at d; exact d.none
    have v : Bits24 (V c) ∧ InRange (V c) := by
      rcases hV with h | h | h <;> rw [h]
      · exact ⟨bits24_zero, inRange_zero⟩
      · exact ⟨⟨1, 7, by norm_num, by norm_num⟩, inRange_mid (by norm_num) (by norm_num)⟩
      · exact ⟨⟨1, 24, by norm_num, by norm_num⟩, inRange_mid (by norm_num) (by norm_num)⟩
    obtain ⟨d, e⟩ := l.taken hb hr hc hK (by rw [s0]; exact bits24_zero) (Or.inl s0) (by rw [s0, sub_zero]; exact v.2) fun w hw => by
      rw [s0, sub_zero] at hw
      rw [hw.exact v.1, s0, zero_add]; exact ⟨v.2, v.2⟩
    rw [s0, sub_zero] at d
    rw [d.exact v.1, s0, zero_add] at e
    exact e.exact v.1

/-! ### the read -/

/-- a square close to 1 belongs to a number close to 1 -/
theorem close_of_square {y e : ℚ} (y0 : 0 < y) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 10) (h1 : 1 - 2 * e + e ^ 2 ≤ y ^ 2) (h2 : y ^ 2 ≤ 1 + 2 * e) : |y - 1| ≤ e := by
  rw [abs_le]
  constructor
  · by_contra hc
    have : y < 1 - e := by linarith [not_le.mp hc]
    nlinarith
  · by_contra hc
    have : 1 + e < y := by linarith [not_le.mp hc]
    nlinarith

/-- a number close to one that is well inside the range is in range -/
theorem range_near {x s : ℚ} (hx : x = 0 ∨ 7 / 8 / 2 ^ 125 ≤ |x| ∧ |x| ≤ 2 ^ 122) (h : |s - x| ≤ 1 / 2 ^ 20 * |x|) : InRange s := by
  rcases hx with rfl | ⟨h1, h2⟩
  · rw [abs_zero, mul_zero, sub_zero] at h; exact Or.inl (abs_nonpos_iff.mp h)
  · right
    have a : |x| ≤ |s| + |s - x| := by have := abs_sub s (s - x); rwa [sub_sub_cancel] at this
    have b : |s| ≤ |s - x| + |x| := by simpa using abs_add_le (s - x) x
    norm_num at h h1 h2 ⊢; constructor <;> linarith

/-- a number of ordinary size divided by the root of 128 -/
theorem root_range {ρ q : ℚ} (r0 : 0 < ρ) (r1 : |ρ ^ 2 / 128 - 1| ≤ 1 / 2 ^ 22) (q1 : 1 / 2 ≤ q) (q2 : q ≤ 2) : InRange (q / ρ) := by
  obtain ⟨z1, z2⟩ := abs_le.mp r1
  norm_num at z1 z2
  have l1 : 2 ≤ ρ := by
    by_contra hc
    have := pow_le_pow_left₀ r0.le (not_le.mp hc).le 2
    norm_num at this; linarith
  have l2 : ρ ≤ 16 := by
    by_contra hc
    have := pow_le_pow_left₀ (by norm_num) (not_le.mp hc).le 2
    norm_num at this; linarith
  refine inRange_mid ?_ ?_ <;> rw [abs_of_pos (by positivity)]
  · rw [le_div_iff₀ r0]; norm_num; linarith
  · rw [div_le_iff₀ r0]; norm_num; linarith

/-- **The rule for the read follows from the lines of the code.** -/
theorem LibStep.read (H : LibStep L Q K V a b S S' out) : ReadRule L.arith Q S' out := by
  obtain ⟨_, h, g, q, k, u, S1, m, w, δ, l⟩ := H
  have off : ∀ i, i < 128 → Q i = 0 → u i = 0 := fun i hi h0 => by
    have := l.root i hi
    rw [l.query.off hi h0, zero_div] at this
    exact this.none
  obtain ⟨r0, r1⟩ := L.root_close
  -- two rows: the query has become 128 times the inverse root of 32768, divided by `root`, about a sixteenth
  have sixteenth : ∀ r r', r < 128 → r' < 128 → r ≠ r' → (∀ i, i < 128 → Q i = if i = r ∨ i = r' then 128 else 0) → ∀ i, i < 128 → i = r ∨ i = r' → 0 < u i ∧ |u i - 1 / 16| ≤ 1 / 16 * (47 / 2 ^ 26) := by
    intro r r' hr hr' hne hQ
    obtain ⟨q1, q2⟩ := l.query.two hr hr' hne hQ
    obtain ⟨v0, v1⟩ := L.rsqrt_close 32768 (by norm_num)
    obtain ⟨v, hv⟩ : ∃ v, v = L.rsqrt 32768 := ⟨_, rfl⟩
    rw [← hv] at q1 q2 v0 v1
    obtain ⟨y, hy⟩ : ∃ y, y = 2048 * v / L.root := ⟨_, rfl⟩
    have y0 : 0 < y := by rw [hy]; positivity
    have ysq : y ^ 2 * (L.root ^ 2 / 128) = v ^ 2 * 32768 := by rw [hy]; field_simp; ring
    obtain ⟨t, ht⟩ : ∃ t, t = L.root ^ 2 / 128 := ⟨_, rfl⟩
    rw [← ht] at ysq r1
    obtain ⟨z1, z2⟩ := abs_le.mp r1
    obtain ⟨z3, z4⟩ := abs_le.mp v1
    rw [← ysq] at z3 z4
    have sq0 : 0 < y ^ 2 := by positivity
    have near1 : |y - 1| ≤ 21 / 2 ^ 25 := by
      refine close_of_square y0 (by norm_num) (by norm_num) ?_ ?_
      · have : y ^ 2 * t ≤ y ^ 2 * (1 + 1 / 2 ^ 22) := mul_le_mul_of_nonneg_left (by linarith) sq0.le
        norm_num at this z3 ⊢; linarith
      · have : y ^ 2 * (1 - 1 / 2 ^ 22) ≤ y ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) sq0.le
        norm_num at this z4 ⊢; linarith
    obtain ⟨n1, n2⟩ := abs_le.mp near1
    -- the two numbers of the query
    have each : ∀ i, i < 128 → q i = 128 * v → 0 < u i ∧ |u i - 1 / 16| ≤ 1 / 16 * (47 / 2 ^ 26) := by
      intro i hi hq
      have c := l.root i hi
      rw [hq, show 128 * v / L.root = y / 16 by rw [hy]; ring] at c
      have c := (c.inside (inRange_mid (by rw [abs_of_pos (by positivity)]; norm_num at n1 ⊢; linarith) (by rw [abs_of_pos (by positivity)]; norm_num at n2 ⊢; linarith))).close
      rw [abs_of_pos (show 0 < y / 16 by positivity)] at c
      obtain ⟨c1, c2⟩ := abs_le.mp c
      norm_num at c1 c2 n1 n2 ⊢
      refine ⟨by linarith, ?_⟩
      rw [abs_le]; constructor <;> linarith
    intro i hi h
    rcases h with rfl | rfl
    · exact each _ hr q1
    · exact each _ hr' q2
  refine ⟨fun hQ c hc => ?_, fun r hr hQ => ?_, fun r r' hr hr' hne hQ c hc i1 i2 p1 p2 => ?_, fun r r' hr hr' hne hQ c hc z' p0 p1 => ?_⟩
  · obtain ⟨s, hs, ho⟩ := l.read c hc
    have s0 := sum_none hs fun i hi => by rw [off i hi (hQ i hi), mul_zero]
    rw [ho.inside (Or.inl s0), s0, round8_zero]
  · -- one row: the query has become `1 / root`
    have q1 : q r = 1 := l.query.one hr hQ
    have c1 := l.root r hr
    rw [q1] at c1
    have c1 := (c1.inside (root_range r0 r1 (by norm_num) (by norm_num))).close
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 / L.root := ⟨_, rfl⟩
    have ρ0 : 0 < ρ := by rw [hρ]; positivity
    have ρr : ρ ^ 2 * (L.root ^ 2 / 128) = 1 / 128 := by rw [hρ]; field_simp
    rw [← hρ, abs_of_pos ρ0] at c1
    obtain ⟨x1, x2⟩ := abs_le.mp c1
    obtain ⟨z1, z2⟩ := abs_le.mp r1
    obtain ⟨t, ht⟩ : ∃ t, t = L.root ^ 2 / 128 := ⟨_, rfl⟩
    rw [← ht] at ρr z1 z2
    have sq0 : 0 < ρ ^ 2 := by positivity
    have b1 : ρ ^ 2 * 128 ≤ 1 + 1 / 2 ^ 21 := by
      have : ρ ^ 2 * (1 - 1 / 2 ^ 22) ≤ ρ ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) sq0.le
      rw [ρr] at this; norm_num at this ⊢; linarith
    have b2 : 1 - 1 / 2 ^ 21 ≤ ρ ^ 2 * 128 := by
      have : ρ ^ 2 * t ≤ ρ ^ 2 * (1 + 1 / 2 ^ 22) := mul_le_mul_of_nonneg_left (by linarith) sq0.le
      rw [ρr] at this; norm_num at this ⊢; linarith
    have u0 : 0 < u r := by norm_num at x1; linarith
    have l1 : ρ * (1 - 1 / 2 ^ 24) ≤ u r := by linarith
    have l2 : u r ≤ ρ * (1 + 1 / 2 ^ 24) := by linarith
    have s1 : (ρ * (1 - 1 / 2 ^ 24)) ^ 2 ≤ u r ^ 2 := pow_le_pow_left₀ (mul_nonneg ρ0.le (by norm_num)) l1 2
    have s2 : u r ^ 2 ≤ (ρ * (1 + 1 / 2 ^ 24)) ^ 2 := pow_le_pow_left₀ u0.le l2 2
    have near1 : |u r ^ 2 * 128 - 1| ≤ 1 / 2 ^ 20 := by
      rw [mul_pow] at s1 s2
      norm_num at s1 s2 b1 b2 ⊢
      rw [abs_le]; constructor <;> linarith
    obtain ⟨t1, t2⟩ := abs_le.mp near1
    have u1 : 1 / 12 ≤ u r := by
      by_contra hc
      have := pow_le_pow_left₀ u0.le (not_le.mp hc).le 2
      norm_num at this t1; linarith
    have u2 : u r ≤ 1 / 11 := by
      by_contra hc
      have := pow_le_pow_left₀ (by norm_num) (not_le.mp hc).le 2
      norm_num at this t2; linarith
    refine ⟨u r, u0, near1, fun c hc hi => ?_⟩
    · obtain ⟨s, hs, ho⟩ := l.read c hc
      have zero : ∀ i, i < 128 → i ≠ r → S' i c * u i = 0 := fun i hi hne => by rw [off i hi (by rw [hQ i hi, ite_eq_right hne]), mul_zero]
      -- the one product is well inside the range
      have pr : S' r c * u r = 0 ∨ 1 / 2 ^ 125 ≤ |S' r c * u r| ∧ |S' r c * u r| ≤ 2 ^ 121 := by
        rcases hi with h | ⟨h1, h2⟩
        · left; rw [h, zero_mul]
        · right
          rw [abs_mul, abs_of_pos u0]
          constructor
          · calc (1 : ℚ) / 2 ^ 125 ≤ 1 / 2 ^ 121 * (1 / 12) := by norm_num
              _ ≤ |S' r c| * u r := mul_le_mul h1 u1 (by norm_num) (abs_nonneg _)
          · calc |S' r c| * u r ≤ 2 ^ 121 * 1 := mul_le_mul h2 (by linarith) u0.le (by norm_num)
              _ = 2 ^ 121 := mul_one _
      have e := sum_close (r := r) (r' := r) (sum_free_one hs hr zero (pr.imp id fun h => le_trans (by norm_num) h.1) (by
        rcases pr with h | h
        · rw [h]; norm_num
        · exact h.2.trans (by norm_num))) fun i hi h1 _ => zero i hi h1
      rw [products_sum, products_abs, one_row (f := fun i => S' i c * u i) hr zero,
        one_row (f := fun i => |S' i c * u i|) hr fun i hi hne => by simp only [zero i hi hne, abs_zero]] at e
      refine ⟨s, ho.inside (range_near (pr.imp id fun h => ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩) (e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))), ?_⟩
      simp only [abs_mul, abs_of_pos u0] at e
      rw [mul_comm (u r) (S' r c), mul_comm (u r) |S' r c|]
      refine e.trans ?_
      have := mul_nonneg (abs_nonneg (S' r c)) u0.le
      norm_num; linarith
  · obtain ⟨a0, a1⟩ := sixteenth r r' hr hr' hne hQ r hr (Or.inl rfl)
    obtain ⟨b0, b1⟩ := sixteenth r r' hr hr' hne hQ r' hr' (Or.inr rfl)
    obtain ⟨s, hs, ho⟩ := l.read c hc
    have zero : ∀ i, i < 128 → i ≠ r → i ≠ r' → S' i c * u i = 0 := fun i hi h1 h2 => by rw [off i hi (by rw [hQ i hi, ite_eq_right (by tauto)]), mul_zero]
    -- each of the two products is 0 or well inside the range
    have pr : ∀ i, 0 ≤ S' i c → WellIn (S' i c) → 0 < u i → |u i - 1 / 16| ≤ 1 / 16 * (47 / 2 ^ 26) → 0 ≤ S' i c * u i ∧ S' i c * u i ≤ 2 ^ 121 ∧ (S' i c * u i = 0 ∨ 7 / 8 / 2 ^ 125 ≤ S' i c * u i) := by
      intro i p hi v0 v1
      obtain ⟨w1, w2⟩ := abs_le.mp v1
      norm_num at w1 w2
      refine ⟨mul_nonneg p v0.le, ?_, ?_⟩
      · have h2 : S' i c ≤ 2 ^ 121 := by
          rcases hi with h | ⟨_, h⟩
          · rw [h]; positivity
          · rwa [abs_of_nonneg p] at h
        calc S' i c * u i ≤ 2 ^ 121 * 1 := mul_le_mul h2 (by linarith) v0.le (by norm_num)
          _ = 2 ^ 121 := mul_one _
      · rcases hi with h | ⟨h, _⟩
        · left; rw [h, zero_mul]
        · right
          rw [abs_of_nonneg p] at h
          calc (7 : ℚ) / 8 / 2 ^ 125 ≤ 1 / 2 ^ 121 * (7 / 128) := by norm_num
            _ ≤ S' i c * u i := mul_le_mul h (by linarith) (by norm_num) p
    obtain ⟨t1, t2, t3⟩ := pr r p1 i1 a0 a1
    obtain ⟨t4, t5, t6⟩ := pr r' p2 i2 b0 b1
    have free : Sum32 Op32 (products (fun i => S' i c) u) s := by
      refine sum_free hs (Or.inl fun i hi => ?_) (fun i hi => ?_) ?_
      · by_cases h1 : i = r
        · rw [h1]; exact t1
        · by_cases h2 : i = r'
          · rw [h2]; exact t4
          · rw [zero i hi h1 h2]
      · by_cases h1 : i = r
        · rw [h1, abs_of_nonneg t1]; exact t3.imp id fun h => le_trans (by norm_num) h
        · by_cases h2 : i = r'
          · rw [h2, abs_of_nonneg t4]; exact t6.imp id fun h => le_trans (by norm_num) h
          · exact Or.inl (zero i hi h1 h2)
      · rw [two_rows (f := fun i => |S' i c * u i|) hr hr' hne fun i hi h1 h2 => by simp only [zero i hi h1 h2, abs_zero], abs_of_nonneg t1, abs_of_nonneg t4]
        norm_num at t2 t5 ⊢; linarith
    have e := sum_close free zero
    rw [products_sum, products_abs, two_rows (f := fun i => S' i c * u i) hr hr' hne zero,
      two_rows (f := fun i => |S' i c * u i|) hr hr' hne fun i hi h1 h2 => by simp only [zero i hi h1 h2, abs_zero]] at e
    simp only [abs_of_nonneg (mul_nonneg p1 a0.le), abs_of_nonneg (mul_nonneg p2 b0.le)] at e
    have rs : InRange s := by
      refine range_near (x := S' r c * u r + S' r' c * u r') ?_ (by rw [abs_of_nonneg (add_nonneg t1 t4)]; exact e.trans (mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg t1 t4)))
      rw [abs_of_nonneg (add_nonneg t1 t4)]
      rcases t3 with h1 | h1 <;> rcases t6 with h2 | h2
      · left; rw [h1, h2, add_zero]
      all_goals right; norm_num at *; constructor <;> linarith
    refine ⟨s, ho.inside rs, ?_⟩
    obtain ⟨a2, a3⟩ := abs_le.mp a1
    obtain ⟨b2, b3⟩ := abs_le.mp b1
    obtain ⟨e1, e2⟩ := abs_le.mp e
    have f1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp a3) p1
    have f2 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp b3) p2
    have f3 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp a2) p1
    have f4 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp b2) p2
    norm_num at e1 e2 f1 f2 f3 f4 ⊢
    rw [abs_le]; constructor <;> linarith
  · -- one of the two products is 0, and the other one is small
    obtain ⟨a0, a1⟩ := sixteenth r r' hr hr' hne hQ r hr (Or.inl rfl)
    obtain ⟨s, hs, ho⟩ := l.read c hc
    have zero : ∀ i, i < 128 → i ≠ r → S' i c * u i = 0 := fun i hi h1 => by
      by_cases h2 : i = r'
      · rw [h2, z', zero_mul]
      · rw [off i hi (by rw [hQ i hi, ite_eq_right (by tauto)]), mul_zero]
    have n : nz (products (fun i => S' i c) u) ≤ 1 := (products_nz {r} fun i hi hm => zero i hi (by simpa using hm)).trans (by simp)
    have sum : (products (fun i => S' i c) u).sum = S' r c * u r := by rw [products_sum]; exact one_row hr zero
    obtain ⟨a2, a3⟩ := abs_le.mp a1
    norm_num at a2 a3
    have top : S' r c / 16 * (1 + 1 / 2 ^ 20) ≤ 2 ^ 126 := by norm_num; linarith
    rcases le_total 0 (S' r c) with h | h
    · have f0 : 0 ≤ S' r c * u r := mul_nonneg h a0.le
      have f1 := mul_le_mul_of_nonneg_left a3 h
      refine ho.low (hs.low n (by rw [sum]; exact le_trans (by norm_num) f0) ?_ ?_) top
      · rw [sum]; norm_num at f1 ⊢; linarith
      · rw [sum]; norm_num at f1 ⊢; linarith
    · have f0 : S' r c * u r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h a0.le
      have f1 : S' r c ≤ S' r c * u r := by
        have := mul_le_mul_of_nonneg_left (show u r ≤ 1 by linarith) (neg_nonneg.mpr h)
        linarith
      obtain ⟨t0, t1⟩ := hs.low (β := 0) n (by rw [sum]; linarith) (by rw [sum]; exact mul_nonpos_of_nonpos_of_nonneg f0 (by norm_num)) (by rw [sum]; linarith [show (0 : ℚ) < 2 ^ 126 by positivity])
      refine ho.low ⟨t0, t1.trans (max_le ?_ (le_max_right _ _))⟩ top
      exact le_trans (by positivity) (le_max_right _ _)

end

/-! ### it exists -/

/-- **The step can be done**: for every library, every query, key and value, all decay and write numbers and every state of finite 32-bit numbers there are a new state, again of finite 32-bit numbers, and a read. -/
theorem libStep_exists (L : Lib) (Q K V : ℕ → ℚ) (a b : ℚ) (S : St) (hS : ∀ r c, r < 128 → c < 128 → Finite32 (S r c)) :
    ∃ S' out, LibStep L Q K V a b S S' out ∧ ∀ r c, r < 128 → c < 128 → Finite32 (S' r c) := by
  have unit : ∀ x : ℕ → ℚ, ∃ u, LibUnit L x u := fun x => ⟨_, _, _, _, ieee32_round _, sumLeft_lim _, lim32_op _, fun i _ => lim32_op _⟩
  obtain ⟨q, hq⟩ := unit Q
  obtain ⟨k, hk⟩ := unit K
  refine ⟨_, _, ⟨hS, _, _, q, k, _, _, _, _, _, {
    shift := lim32_op _, rate := lim32_op _, query := hq, key := hk, root := fun i _ => lim32_op _, decay := fun r c _ _ => lim32_op (S r c * L.exp _), mem := fun c _ => sumLeft_lim _, diff := fun c _ => lim32_op _,
    gate := fun c _ => lim32_op _, write := fun r c _ _ => ⟨_, Or.inl (lim32_op _), lim32_op _⟩, read := fun c _ => libRow_exists _ }⟩, fun r c _ _ => lim32_finite _⟩

end Chip
