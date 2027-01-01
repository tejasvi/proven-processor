/-
Chip.FloatSay: the next token of the whole model in the arithmetic of the machine.  The 32 original layers, the last norm and the output head compute with 16-bit and 32-bit numbers;
what is assumed about each single operation stands in `Chip.Arith` and in `NormRuleG`.  Whatever these rules leave open, the original layers give the stream back unchanged, and the
row of the token that the machine tells scores at least 8,192 above every other row of the vocabulary.
-/
import Chip.Arith
import Chip.Next

open scoped BigOperators

namespace Chip

open M (Tok)

/-! ### the definitions -/

/-- the whole stream at a machine token behind the machine's last layer: 0 in the 2,560 original columns, `y` in the 1,408 machine columns -/
def behindQ (y : Col) : ℕ → ℚ := fun k => if k < 2560 then 0 else y (k - 2560)

/-- the 3,968 products of row `w` of a matrix with a stream -/
def prods (w n : ℕ → ℚ) : List ℚ := (List.range 3968).map fun k => w k * n k

/-- **Rule for norms with gains**: if the squares add up to at most `2 ^ 126`, then with the mean square of the vector `x` (plus epsilon) there is a factor `f` close to 1 / its root, and every result is the
rounded value of a number close to `x k * f * (1 + g k)`, where `g k` is the stored gain: wherever this number is 0, or this number and its two factors are well inside the range of the format. -/
def NormRuleG (A : Arith) (N : ℕ) (g x n : ℕ → ℚ) : Prop :=
  ∑ k ∈ Finset.range N, x k ^ 2 ≤ 2 ^ 126 → ∃ f : ℚ, 0 < f ∧ |f ^ 2 * ((∑ k ∈ Finset.range N, x k ^ 2) / N + 1 / 10 ^ 6) - 1| ≤ 1 / 4096 ∧
    ∀ k, k < N → x k * f * (1 + g k) = 0 ∨ WellIn (x k * f) ∧ WellIn (1 + g k) ∧ WellIn (x k * f * (1 + g k)) → ∃ y, n k = A.rb y ∧ |y - x k * f * (1 + g k)| ≤ |x k * f * (1 + g k)| / 4096

/-- The stored numbers of one original layer.  `gate`: the rows that give the 4,096 gate numbers, `in_proj_z.weight` of a recurrent layer, the second half of the rows of each head in
`q_proj.weight` of a full attention layer; `out`: `out_proj.weight` or `o_proj.weight`.  In `gate`, `ffGate`, `ffUp` the row comes first and the column of the stream second; in `out`
and `down` the column of the stream comes first. -/
structure LayerQ where
  gain1 : ℕ → ℚ
  gate : ℕ → ℕ → ℚ
  out : ℕ → ℕ → ℚ
  gain2 : ℕ → ℚ
  ffGate : ℕ → ℕ → ℚ
  ffUp : ℕ → ℕ → ℚ
  down : ℕ → ℕ → ℚ

/-- the stored numbers in the machine columns that shut an original layer at a machine token (the same facts as `Muted`) -/
structure MutedQ (L : LayerQ) : Prop where
  gain : L.gain1 2776 = 0
  gate : ∀ i, i < 4096 → ∀ s, s < 1408 → L.gate i (2560 + s) = if s = 216 then -65 / 4 else 0
  ffGate : ∀ i, i < 9216 → ∀ s, s < 1408 → L.ffGate i (2560 + s) = 0
  ffUp : ∀ i, i < 9216 → ∀ s, s < 1408 → L.ffUp i (2560 + s) = 0

/-- The numbers that an original layer computes at one position: the normed stream `n₁`, the gate numbers `z`, what the layer reads from its state (or from the keys and values of all
positions) `m`, the gated numbers `p`, the first change of the stream `d`, the stream `h` behind it, the second normed stream `n₂`, gate rows `g`, up rows `u`, their products `e`, and
the second change `c`. -/
structure Way where
  n₁ : ℕ → ℚ
  z : ℕ → ℚ
  m : ℕ → ℚ
  p : ℕ → ℚ
  d : ℕ → ℚ
  h : ℕ → ℚ
  n₂ : ℕ → ℚ
  g : ℕ → ℚ
  u : ℕ → ℚ
  e : ℕ → ℚ
  c : ℕ → ℚ

/-- One original layer in the machine's arithmetic takes the stream `x` to `y`.  `act` is the activation of the gates.  Nothing is said about the numbers `m`: they are any numbers.
(This is an assumption about the layer's states: that they hold no infinite and no undefined number.) -/
structure Goes (A : Arith) (L : LayerQ) (act : ℚ → ℚ) (x : ℕ → ℚ) (W : Way) (y : ℕ → ℚ) : Prop where
  norm1 : NormRuleG A 3968 L.gain1 x W.n₁
  gates : ∀ i, i < 4096 → RowRule A (prods (L.gate i) W.n₁) (W.z i)
  gated : ∀ i, i < 4096 → RowRule A [W.m i * act (W.z i)] (W.p i)
  out : ∀ k, k < 3968 → RowRule A ((List.range 4096).map fun i => L.out k i * W.p i) (W.d k)
  sum1 : ∀ k, k < 3968 → RowRule A [x k, W.d k] (W.h k)
  norm2 : NormRuleG A 3968 L.gain2 W.h W.n₂
  ffGate : ∀ i, i < 9216 → RowRule A (prods (L.ffGate i) W.n₂) (W.g i)
  ffUp : ∀ i, i < 9216 → RowRule A (prods (L.ffUp i) W.n₂) (W.u i)
  prod : ∀ i, i < 9216 → RowRule A [A.silu16 (W.g i) * W.u i] (W.e i)
  down : ∀ k, k < 3968 → RowRule A ((List.range 9216).map fun i => L.down k i * W.e i) (W.c k)
  sum2 : ∀ k, k < 3968 → RowRule A [W.h k, W.c k] (y k)

/-- the original layers, one after the other: `true` a recurrent layer, whose gates go through the SiLU, `false` a full attention layer, whose gates go through the sigmoid -/
def AllGo (A : Arith) : List (LayerQ × Bool) → (ℕ → ℚ) → (ℕ → ℚ) → Prop
  | [], x, y => ∀ k, k < 3968 → y k = x k
  | (L, r) :: Ls, x, y => ∃ W z, Goes A L (if r = true then A.silu else A.sigm) x W z ∧ AllGo A Ls z y

/-- the gains of the last norm, and the rows of the output head, which is the embedding table itself -/
structure OutQ where
  gain : ℕ → ℚ
  row : ℕ → ℕ → ℚ

/-- their stored numbers in the machine columns (the same facts as `Stored`) -/
structure StoredQ (txt : ℕ → ℕ) (O : OutQ) : Prop where
  gain : ∀ s, s < 1408 → O.gain (2560 + s) = if 194 ≤ s ∧ s < 215 then 2 ^ 20 else if s = 217 then 2 ^ 60 else -1
  row : ∀ r, r < 478656 → ∀ s, s < 1408 → O.row r (2560 + s) = val16 (vrow txt r s)

/-- the 32 original layers and the output side of the published model: any numbers in the original columns, the stored ones in the machine columns -/
structure TailQ (txt : ℕ → ℕ) where
  layers : List (LayerQ × Bool)
  muted : ∀ l ∈ layers, MutedQ l.1
  out : OutQ
  stored : StoredQ txt out

/-- The numbers `sc` can be the scores of the 478,656 rows when the machine columns behind the eleventh layer are `y`: some results of all operations follow the rules. -/
def ScoresF (A : Arith) {txt : ℕ → ℕ} (W : TailQ txt) (y : Col) (sc : ℕ → ℚ) : Prop :=
  ∃ x n, AllGo A W.layers (behindQ y) x ∧ NormRuleG A 3968 W.out.gain x n ∧ ∀ r, r < 478656 → RowRule A (prods (W.out.row r) n) (sc r)

/-- Row `r` is the next token by a wide margin: whatever the original layers read from their states and whatever the rules leave open, its score lies at least 8,192 above every
other one. -/
def NextF (A : Arith) {txt : ℕ → ℕ} (W : TailQ txt) (y : Col) (r : ℕ) : Prop :=
  r < 478656 ∧ ∀ sc, ScoresF A W y sc → ∀ r', r' < 478656 → r' ≠ r → sc r' + 8192 ≤ sc r

/-! ### sums over rows -/

theorem sum_range_map (f : ℕ → ℚ) (N : ℕ) : ((List.range N).map f).sum = ∑ k ∈ Finset.range N, f k := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem prods_sum (w n : ℕ → ℚ) : (prods w n).sum = ∑ k ∈ Finset.range 3968, w k * n k := sum_range_map _ _
theorem prods_abs (w n : ℕ → ℚ) : ((prods w n).map abs).sum = ∑ k ∈ Finset.range 3968, |w k * n k| := by
  unfold prods; rw [List.map_map]; exact sum_range_map _ _
theorem prods_len (w n : ℕ → ℚ) : (prods w n).length = 3968 := by simp [prods]

section
variable {A : Arith}

theorem rb_zero (A : Arith) : A.rb 0 = 0 := A.rb_short 0 short_zero
/-- a row of zeros gives 0 -/
theorem RowRule.zeros {ts : List ℚ} {out : ℚ} (h : RowRule A ts out) (h0 : ∀ t ∈ ts, t = 0) : out = 0 := by
  have a : (ts.map abs).sum = 0 := List.sum_eq_zero fun y hy => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    rw [h0 t ht, abs_zero]
  rw [h.1 (exact24_of 0 (fun t ht => ⟨0, by rw [h0 t ht]; simp⟩) (by rw [a]; norm_num) (by norm_num) (by norm_num)), List.sum_eq_zero h0, rb_zero]
/-- the sum before the last rounding is off by at most 1/2048 of the sizes, when these do not add up to more than `2 ^ 126` -/
theorem RowRule.close {w n : ℕ → ℚ} {out : ℚ} (h : RowRule A (prods w n) out) (h0 : ∑ k ∈ Finset.range 3968, |w k * n k| ≤ 2 ^ 126) :
    ∃ s, out = A.rb s ∧ |s - ∑ k ∈ Finset.range 3968, w k * n k| ≤ (∑ k ∈ Finset.range 3968, |w k * n k|) / 2048 + 1 / 2 ^ 80 := by
  have b : 0 ≤ ∑ k ∈ Finset.range 3968, |w k * n k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  rw [← prods_abs] at h0 b ⊢
  rw [← prods_sum]
  obtain ⟨s, h1, h2, _⟩ := h.bound (m := 3968) (le_of_eq (prods_len w n)) (by norm_num) h0
  refine ⟨s, h1, h2.trans ?_⟩
  norm_num; linarith

/-- between two short numbers rounding stays between them -/
theorem rb_between {lo hi y : ℚ} (hl : Short lo) (hh : Short hi) (h1 : lo ≤ y) (h2 : y ≤ hi) : lo ≤ A.rb y ∧ A.rb y ≤ hi := by
  have a := A.rb_mono _ _ h1
  have b := A.rb_mono _ _ h2
  rw [A.rb_short _ hl] at a
  rw [A.rb_short _ hh] at b
  exact ⟨a, b⟩
theorem short_lo : Short (125 / 2) := ⟨125, -1, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem short_hi : Short (253 / 4) := ⟨253, -2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- a sum over the machine columns of a function that is 0 outside of the code columns and of column 216 -/
theorem sum_machineQ (F : ℕ → ℚ) (h : ∀ s, ¬(194 ≤ s ∧ s < 215) → s ≠ 216 → F s = 0) :
    ∑ s ∈ Finset.range 1408, F s = ∑ i ∈ Finset.range 21, F (194 + i) + F 216 := by
  have low : ∑ s ∈ Finset.range 194, F s = 0 := Finset.sum_eq_zero fun s hs => by
    have := Finset.mem_range.mp hs
    exact h s (by omega) (by omega)
  have high : ∑ i ∈ Finset.range 1193, F (194 + (21 + i)) = F 216 := by
    have : F (194 + (21 + 1)) = F 216 := rfl
    rw [← this]
    refine Finset.sum_eq_single 1 (fun i _ hi => h _ (by omega) (by omega)) fun hh => ?_
    exact absurd (Finset.mem_range.mpr (by norm_num)) hh
  have split : ∑ s ∈ Finset.range 1408, F s =
      ∑ s ∈ Finset.range 194, F s + (∑ i ∈ Finset.range 21, F (194 + i) + ∑ i ∈ Finset.range 1193, F (194 + (21 + i))) := by
    have e1 := Finset.sum_range_add F 194 (21 + 1193)
    have e2 := Finset.sum_range_add (fun i => F (194 + i)) 21 1193
    rw [e2] at e1
    exact e1
  rw [split, low, high, zero_add]
/-- a sum over the whole stream of a function that is 0 in the original columns -/
theorem sum_original (F : ℕ → ℚ) (h : ∀ k, k < 2560 → F k = 0) : ∑ k ∈ Finset.range 3968, F k = ∑ s ∈ Finset.range 1408, F (2560 + s) := by
  rw [show 3968 = 2560 + 1408 from rfl, Finset.sum_range_add, Finset.sum_eq_zero fun k hk => h k (Finset.mem_range.mp hk), zero_add]

/-! ### the stream behind the machine and its norm -/

variable {y : Col} {t : Tok} (hy : Spells y t) {x : ℕ → ℚ} (hx : ∀ k, k < 3968 → x k = behindQ y k)

/-- the sign of code bit `i` of a token -/
def sg (t : Tok) (i : ℕ) : ℚ := 2 * B (codeBit t.fam t.pay i = true) - 1
theorem sg_cases (t : Tok) (i : ℕ) : sg t i = 1 ∨ sg t i = -1 := by
  unfold sg; by_cases h : codeBit t.fam t.pay i = true
  · left; rw [B_true h]; norm_num
  · right; rw [B_false h]; norm_num

include hx in
theorem col_x (s : ℕ) (hs : s < 1408) : x (2560 + s) = y s := by
  rw [hx _ (by omega)]; unfold behindQ; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
include hx in
theorem col_o (k : ℕ) (hk : k < 2560) : x k = 0 := by
  rw [hx _ (by omega)]; unfold behindQ; rw [ite_eq_left hk]

include hy hx

/-- every column holds a short number -/
theorem short_x (k : ℕ) (hk : k < 3968) : Short (x k) := by
  by_cases h : k < 2560
  · rw [col_o hx k h]; exact short_zero
  obtain ⟨s, rfl⟩ : ∃ s, k = 2560 + s := ⟨k - 2560, by omega⟩
  rw [col_x hx s (by omega)]
  by_cases h1 : 194 ≤ s ∧ s < 215
  · obtain ⟨i, rfl⟩ : ∃ i, s = 194 + i := ⟨s - 194, by omega⟩
    rw [hy.code i (by omega)]
    have : (2 * B (codeBit t.fam t.pay i = true) - 1 : ℚ) = 1 ∨ (2 * B (codeBit t.fam t.pay i = true) - 1 : ℚ) = -1 := sg_cases t i
    rcases this with h | h <;> rw [h]
    · exact ⟨1, -20, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨-1, -20, by norm_num, by norm_num, by norm_num, by norm_num⟩
  by_cases h2 : s = 216
  · subst h2; rw [hy.own]; exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [hy.rest s h1 h2]; exact short_zero

theorem square_x : ∑ k ∈ Finset.range 3968, x k ^ 2 = 1 + 21 / 2 ^ 40 := by
  rw [sum_original _ fun k hk => by rw [col_o hx k hk]; norm_num]
  have e : ∑ s ∈ Finset.range 1408, x (2560 + s) ^ 2 = ∑ s ∈ Finset.range 1408, y s ^ 2 :=
    Finset.sum_congr rfl fun s hs => by rw [col_x hx s (Finset.mem_range.mp hs)]
  rw [e, sum_machineQ (fun s => y s ^ 2) fun s h1 h2 => by rw [hy.rest s h1 h2]; norm_num, hy.own]
  have : ∀ i ∈ Finset.range 21, y (194 + i) ^ 2 = 1 / 2 ^ 40 := by
    intro i hi
    rw [hy.code i (Finset.mem_range.mp hi)]
    have : (2 * B (codeBit t.fam t.pay i = true) - 1 : ℚ) = 1 ∨ (2 * B (codeBit t.fam t.pay i = true) - 1 : ℚ) = -1 := sg_cases t i
    rcases this with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range]; norm_num

/-- the factor of the norm lies between 62.7 and 63 -/
theorem factor {f : ℚ} (f0 : 0 < f) (h : |f ^ 2 * ((∑ k ∈ Finset.range 3968, x k ^ 2) / (3968 : ℕ) + 1 / 10 ^ 6) - 1| ≤ 1 / 4096) : 627 / 10 ≤ f ∧ f ≤ 63 := by
  rw [square_x hy hx] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  norm_num at h1 h2
  constructor
  · by_contra hc
    have : f ^ 2 ≤ (627 / 10) ^ 2 := pow_le_pow_left₀ f0.le (not_le.mp hc).le 2
    norm_num at this; linarith
  · by_contra hc
    have : (63 : ℚ) ^ 2 ≤ f ^ 2 := pow_le_pow_left₀ (by norm_num) (not_le.mp hc).le 2
    norm_num at this; linarith

/-- what the norm gives at a machine token: 0 where the stream or the factor `1 + gain` is 0, and numbers between 62.5 and 63.25 in column 216 without a gain and, with the gain
`2 ^ 20`, in the code columns -/
theorem normed {g n : ℕ → ℚ} (h : NormRuleG A 3968 g x n) :
    (∀ k, k < 3968 → x k = 0 ∨ g k = -1 → n k = 0) ∧ (g 2776 = 0 → 125 / 2 ≤ n 2776 ∧ n 2776 ≤ 253 / 4) ∧
      ((∀ i, i < 21 → g (2560 + (194 + i)) = 2 ^ 20) → ∀ i, i < 21 → ∃ N, 125 / 2 ≤ N ∧ N ≤ 253 / 4 ∧ n (2560 + (194 + i)) = sg t i * N) := by
  obtain ⟨f, f0, hf, h⟩ := h (by rw [square_x hy hx]; norm_num)
  obtain ⟨f1, f2⟩ := factor hy hx f0 hf
  refine ⟨fun k hk h0 => ?_, fun hg => ?_, fun hg i hi => ?_⟩
  · have z : x k * f * (1 + g k) = 0 := by rcases h0 with h0 | h0 <;> rw [h0] <;> ring
    obtain ⟨w, hw, hc⟩ := h k hk (Or.inl z)
    rw [z, abs_zero, zero_div, sub_zero] at hc
    rw [hw, abs_nonpos_iff.mp hc, rb_zero]
  · have x1 : x 2776 = 1 := by have := col_x hx 216 (by norm_num); rw [hy.own] at this; exact this
    have i1 : WellIn f := wellIn_mid (by rw [abs_of_pos f0]; norm_num; linarith) (by rw [abs_of_pos f0]; norm_num; linarith)
    obtain ⟨w, hw, hc⟩ := h 2776 (by norm_num) (Or.inr (by rw [x1, hg, add_zero, mul_one, one_mul]; exact ⟨i1, wellIn_nat (n := 1) (by norm_num) |> fun h => by simpa using h, i1⟩))
    rw [x1, hg, add_zero, mul_one, one_mul, abs_of_pos f0] at hc
    obtain ⟨c1, c2⟩ := abs_le.mp hc
    rw [hw]
    exact rb_between short_lo short_hi (by linarith) (by linarith)
  · obtain ⟨F, hF⟩ : ∃ F : ℚ, F = f * (1 + 2 ^ 20) / 2 ^ 20 := ⟨_, rfl⟩
    have F1 : 627 / 10 ≤ F := by rw [hF]; norm_num; linarith
    have F2 : F ≤ 6301 / 100 := by rw [hF]; norm_num; linarith
    have e : sg t i / 2 ^ 20 * f * (1 + 2 ^ 20) = sg t i * F := by rw [hF]; ring
    have s1 : |sg t i| = 1 := by rcases sg_cases t i with h | h <;> rw [h] <;> norm_num
    have xi : x (2560 + (194 + i)) = sg t i / 2 ^ 20 := by rw [col_x hx _ (by omega), hy.code i hi]; rfl
    obtain ⟨w, hw, hc⟩ := h (2560 + (194 + i)) (by omega) (by
      right
      rw [hg i hi, xi, e]
      refine ⟨wellIn_mid ?_ ?_, wellIn_mid (by norm_num) (by norm_num), wellIn_mid ?_ ?_⟩
      · rw [abs_mul, abs_div, s1, abs_of_pos f0]; norm_num; linarith
      · rw [abs_mul, abs_div, s1, abs_of_pos f0]; norm_num; linarith
      · rw [abs_mul, s1, one_mul, abs_of_pos (show 0 < F by linarith)]; norm_num; linarith
      · rw [abs_mul, s1, one_mul, abs_of_pos (show 0 < F by linarith)]; norm_num; linarith)
    rw [hg i hi, xi, e] at hc
    rcases sg_cases t i with hs | hs
    · rw [hs, one_mul, abs_of_pos (show 0 < F by linarith)] at hc
      obtain ⟨c1, c2⟩ := abs_le.mp hc
      obtain ⟨d1, d2⟩ := rb_between (A := A) short_lo short_hi (show 125 / 2 ≤ w by linarith) (show w ≤ 253 / 4 by linarith)
      exact ⟨A.rb w, d1, d2, by rw [hw, hs, one_mul]⟩
    · rw [hs, neg_one_mul, abs_neg F, abs_of_pos (show 0 < F by linarith)] at hc
      obtain ⟨c1, c2⟩ := abs_le.mp hc
      obtain ⟨d1, d2⟩ := rb_between (A := A) short_hi.neg short_lo.neg (show -(253 / 4) ≤ w by linarith) (show w ≤ -(125 / 2) by linarith)
      exact ⟨-A.rb w, by linarith, by linarith, by rw [hw, hs]; ring⟩

/-! ### an original layer gives the stream back -/

/-- At a machine token an original layer changes nothing, to the last bit: its gate numbers lie below -512, the activation makes them 0, every later product is 0, and the rounded sum
of a stored number with 0 is this number. -/
theorem Goes.same {L : LayerQ} (hL : MutedQ L) {act : ℚ → ℚ} (ha : ∀ z, z ≤ -128 → act z = 0) {W : Way} {x' : ℕ → ℚ} (h : Goes A L act x W x') :
    ∀ k, k < 3968 → x' k = behindQ y k := by
  obtain ⟨n0, n6, _⟩ := normed hy hx h.norm1
  obtain ⟨a1, a2⟩ := n6 hL.gain
  -- the gates
  have gz : ∀ i, i < 4096 → W.p i = 0 := by
    intro i hi
    have term : ∀ k, k < 3968 → k ≠ 2776 → L.gate i k * W.n₁ k = 0 := by
      intro k hk hne
      by_cases ho : k < 2560
      · rw [n0 k hk (Or.inl (col_o hx k ho)), mul_zero]
      · have := hL.gate i hi (k - 2560) (by omega)
        rw [show 2560 + (k - 2560) = k by omega, ite_eq_right (by omega)] at this
        rw [this, zero_mul]
    have g6 : L.gate i 2776 = -65 / 4 := by have := hL.gate i hi 216 (by norm_num); rwa [ite_eq_left rfl] at this
    have mem : 2776 ∈ Finset.range 3968 := Finset.mem_range.mpr (by norm_num)
    have sizes : ∑ k ∈ Finset.range 3968, |L.gate i k * W.n₁ k| = -(-65 / 4 * W.n₁ 2776) := by
      rw [Finset.sum_eq_single 2776 (fun k hk hne => by rw [term k (Finset.mem_range.mp hk) hne, abs_zero]) fun hn => absurd mem hn, g6, abs_of_neg (show -65 / 4 * W.n₁ 2776 < 0 by linarith)]
    obtain ⟨s, hs, hc⟩ := (h.gates i hi).close (by rw [sizes]; norm_num; linarith)
    rw [sizes, Finset.sum_eq_single 2776 (fun k hk hne => term k (Finset.mem_range.mp hk) hne) fun hn => absurd mem hn, g6] at hc
    have s1 : s ≤ -512 := by have := (abs_le.mp hc).2; linarith
    have z1 : W.z i ≤ -512 := by
      rw [hs]
      have := A.rb_mono _ _ s1
      rwa [A.rb_short (-512) ⟨-1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩] at this
    have g := h.gated i hi
    rw [ha _ (by linarith), mul_zero] at g
    exact g.one short_zero
  have dz : ∀ k, k < 3968 → W.d k = 0 := fun k hk => (h.out k hk).zeros fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    rw [gz i (List.mem_range.mp hi), mul_zero]
  have hh : ∀ k, k < 3968 → W.h k = behindQ y k := fun k hk => by
    have g := h.sum1 k hk
    rw [dz k hk] at g
    have sx := short_x hy hx k hk
    rw [g.pair sx short_zero (by rwa [add_zero]), add_zero, hx k hk]
  -- the feed-forward part
  obtain ⟨m0, _, _⟩ := normed hy hh h.norm2
  have ff : ∀ w : ℕ → ℚ, (∀ s, s < 1408 → w (2560 + s) = 0) → ∀ v ∈ prods w W.n₂, v = 0 := by
    intro w hw v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    have hk := List.mem_range.mp hk
    by_cases ho : k < 2560
    · rw [m0 k hk (Or.inl (col_o hh k ho)), mul_zero]
    · have := hw (k - 2560) (by omega)
      rw [show 2560 + (k - 2560) = k by omega] at this
      rw [this, zero_mul]
  have ez : ∀ i, i < 9216 → W.e i = 0 := by
    intro i hi
    have g := h.prod i hi
    rw [(h.ffUp i hi).zeros (ff _ (hL.ffUp i hi)), mul_zero] at g
    exact g.one short_zero
  have cz : ∀ k, k < 3968 → W.c k = 0 := fun k hk => (h.down k hk).zeros fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    rw [ez i (List.mem_range.mp hi), mul_zero]
  intro k hk
  have g := h.sum2 k hk
  rw [cz k hk] at g
  have sx := short_x hy hh k hk
  rw [g.pair sx short_zero (by rwa [add_zero]), add_zero, hh k hk]

end

/-- … and so do any number of them -/
theorem AllGo.same {A : Arith} {y : Col} {t : Tok} (hy : Spells y t) (Ls : List (LayerQ × Bool)) (hL : ∀ l ∈ Ls, MutedQ l.1) {x x' : ℕ → ℚ}
    (hx : ∀ k, k < 3968 → x k = behindQ y k) (h : AllGo A Ls x x') : ∀ k, k < 3968 → x' k = behindQ y k := by
  induction Ls generalizing x with
  | nil => exact fun k hk => (h k hk).trans (hx k hk)
  | cons l Ls ih =>
    obtain ⟨L, r⟩ := l
    obtain ⟨W, z, h1, h2⟩ := h
    have ha : ∀ z, z ≤ -128 → (if r = true then A.silu else A.sigm) z = 0 := by
      intro z hz
      cases r
      · exact A.sigm_zero z hz
      · exact A.silu_zero z (Or.inl hz)
    exact ih (fun l hl => hL l (List.mem_cons_of_mem _ hl)) (h1.same hy hx (hL _ List.mem_cons_self) ha) h2

/-! ### the scores -/

theorem short_top : Short 163840 := ⟨5, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem short_next : Short 155648 := ⟨19, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem short_wide : Short (2 ^ 20) := ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩

section
variable {A : Arith} {txt : ℕ → ℕ} {O : OutQ} (hO : StoredQ txt O) {y : Col} {t : Tok} (hy : Spells y t) {x n : ℕ → ℚ} (hx : ∀ k, k < 3968 → x k = behindQ y k)
  (hn : NormRuleG A 3968 O.gain x n)
include hO hy hx hn

/-- the products of a row with the normed stream: 21 numbers `± 128 N` with `N` between 62.5 and 63.25, the sign saying whether row and token agree in this bit; none for a row
without a code -/
theorem row_terms : ∃ N : ℕ → ℚ, (∀ i, i < 21 → 125 / 2 ≤ N i ∧ N i ≤ 253 / 4) ∧ ∀ r, r < 478656 → ∀ G : ℚ → ℚ, G 0 = 0 →
    ∑ k ∈ Finset.range 3968, G (O.row r k * n k) = ∑ i ∈ Finset.range 21, G (match rowCode r with | none => 0 | some c => 128 * (sg c i * sg t i * N i)) := by
  obtain ⟨n0, _, nc⟩ := normed hy hx hn
  have nc := nc fun i hi => by rw [hO.gain _ (by omega), ite_eq_left (by omega)]
  have ex : ∀ i, ∃ N, i < 21 → 125 / 2 ≤ N ∧ N ≤ 253 / 4 ∧ n (2560 + (194 + i)) = sg t i * N := by
    intro i
    by_cases hi : i < 21
    · obtain ⟨N, h⟩ := nc i hi; exact ⟨N, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose N hN using ex
  refine ⟨N, fun i hi => ⟨(hN i hi).1, (hN i hi).2.1⟩, fun r hr G G0 => ?_⟩
  rw [sum_original _ fun k hk => by rw [n0 k (by omega) (Or.inl (col_o hx k hk)), mul_zero, G0]]
  -- the columns that the head does not see
  have z : ∀ s, s < 1408 → ¬(194 ≤ s ∧ s < 215) → n (2560 + s) = 0 := by
    intro s hs h1
    by_cases h6 : s = 216
    · exact n0 _ (by omega) (Or.inr (by rw [hO.gain s hs, ite_eq_right h1, ite_eq_right (by omega)]))
    · exact n0 _ (by omega) (Or.inl (by rw [col_x hx s hs, hy.rest s h1 h6]))
  have big : ∀ s, ¬s < 1408 → ∀ F : ℕ → ℚ, (if s < 1408 then F s else 0) = 0 := fun s hs F => ite_eq_right hs
  have e : ∑ s ∈ Finset.range 1408, G (O.row r (2560 + s) * n (2560 + s)) = ∑ s ∈ Finset.range 1408, if s < 1408 then G (O.row r (2560 + s) * n (2560 + s)) else 0 :=
    Finset.sum_congr rfl fun s hs => (ite_eq_left (Finset.mem_range.mp hs)).symm
  rw [e, sum_machineQ (fun s => if s < 1408 then G (O.row r (2560 + s) * n (2560 + s)) else 0) fun s h1 _ => ?_]
  · rw [ite_eq_left (by norm_num), z 216 (by norm_num) (by omega), mul_zero, G0, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    rw [ite_eq_left (by omega), hO.row r hr _ (by omega), val_code txt r i hi, (hN i hi).2.2]
    cases rowCode r with
    | none => simp only [zero_mul]
    | some c => simp only [sg]; exact congrArg G (by ring)
  · by_cases hs : s < 1408
    · rw [ite_eq_left hs, z s hs h1, mul_zero, G0]
    · exact ite_eq_right hs

variable {sc : ℕ → ℚ} (hs : ∀ r, r < 478656 → RowRule A (prods (O.row r) n) (sc r))
include hs

/-- The scores in the machine's arithmetic: the row with the token's code has at least 163,840, every other row at most 155,648, and all lie within `2 ^ 20`. -/
theorem score_bounds {r₀ : ℕ} (h0 : r₀ < 478656) (hf : t.fam < 32) (hp : t.pay < 65536) (h1 : rowCode r₀ = some t)
    (h2 : ∀ r, r < 478656 → r ≠ r₀ → ∀ c, rowCode r = some c → c.fam < 32 ∧ c.pay < 65536 ∧ c ≠ t) :
    163840 ≤ sc r₀ ∧ (∀ r, r < 478656 → r ≠ r₀ → sc r ≤ 155648) ∧ ∀ r, r < 478656 → |sc r| ≤ 2 ^ 20 := by
  obtain ⟨N, hN, key⟩ := row_terms hO hy hx hn
  have one : ∀ (c : Tok) i, sg c i * sg t i = 1 ∨ sg c i * sg t i = -1 := by
    intro c i
    rcases sg_cases c i with a | a <;> rcases sg_cases t i with b | b <;> rw [a, b] <;> norm_num
  have small : ∀ r, r < 478656 → ∑ k ∈ Finset.range 3968, |O.row r k * n k| ≤ 170016 := by
    intro r hr
    rw [key r hr abs abs_zero]
    have : ∀ i ∈ Finset.range 21, |(match rowCode r with | none => 0 | some c => 128 * (sg c i * sg t i * N i) : ℚ)| ≤ 8096 := by
      intro i hi
      obtain ⟨a, b⟩ := hN i (Finset.mem_range.mp hi)
      cases rowCode r with
      | none => simp only [abs_zero]; norm_num
      | some c =>
        simp only
        rcases one c i with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range]; norm_num
  refine ⟨?_, fun r hr hne => ?_, fun r hr => ?_⟩
  · obtain ⟨s, e, hc⟩ := (hs r₀ h0).close ((small r₀ h0).trans (by norm_num))
    have k := key r₀ h0 id rfl
    rw [h1] at k
    simp only [id] at k
    have low : (168000 : ℚ) ≤ ∑ i ∈ Finset.range 21, 128 * (sg t i * sg t i * N i) := by
      have : ∀ i ∈ Finset.range 21, (8000 : ℚ) ≤ 128 * (sg t i * sg t i * N i) := by
        intro i hi
        have a := (hN i (Finset.mem_range.mp hi)).1
        have : sg t i * sg t i = 1 := by rcases sg_cases t i with h | h <;> rw [h] <;> norm_num
        rw [this]; linarith
      refine le_trans ?_ (Finset.sum_le_sum this)
      rw [Finset.sum_const, Finset.card_range]; norm_num
    rw [k] at hc
    have := small r₀ h0
    have s1 : 163840 ≤ s := by have := (abs_le.mp hc).1; linarith
    have := A.rb_mono _ _ s1
    rwa [A.rb_short _ short_top, ← e] at this
  · obtain ⟨s, e, hc⟩ := (hs r hr).close ((small r hr).trans (by norm_num))
    have k := key r hr id rfl
    simp only [id] at k
    have up : ∑ i ∈ Finset.range 21, (match rowCode r with | none => 0 | some c => 128 * (sg c i * sg t i * N i) : ℚ) ≤ 153920 := by
      cases hr' : rowCode r with
      | none => simp only [Finset.sum_const_zero]; norm_num
      | some c =>
        simp only
        obtain ⟨a, b, d⟩ := h2 r hr hne c hr'
        obtain ⟨j, hj, hd⟩ : ∃ j, j < 21 ∧ codeBit c.fam c.pay j ≠ codeBit t.fam t.pay j := by
          by_contra hh
          push Not at hh
          obtain ⟨e1, e2⟩ := code_ext a b hf hp hh
          exact d (by cases c; cases t; simp only at e1 e2; rw [e1, e2])
        have neg1 : sg c j * sg t j = -1 := by
          unfold sg
          cases h1 : codeBit c.fam c.pay j <;> cases h2 : codeBit t.fam t.pay j
          · rw [h1, h2] at hd; exact absurd rfl hd
          · norm_num [B]
          · norm_num [B]
          · rw [h1, h2] at hd; exact absurd rfl hd
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj), neg1]
        have rest : ∑ i ∈ (Finset.range 21).erase j, 128 * (sg c i * sg t i * N i) ≤ ∑ i ∈ (Finset.range 21).erase j, (8096 : ℚ) :=
          Finset.sum_le_sum fun i hi => by
            obtain ⟨a, b⟩ := hN i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi))
            rcases one c i with h | h <;> rw [h] <;> linarith
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range] at rest
        have := (hN j hj).1
        norm_num at rest ⊢
        linarith
    rw [k] at hc
    have := small r hr
    have s1 : s ≤ 155648 := by have := (abs_le.mp hc).2; linarith
    have := A.rb_mono _ _ s1
    rwa [A.rb_short _ short_next, ← e] at this
  · obtain ⟨s, e, hc⟩ := (hs r hr).close ((small r hr).trans (by norm_num))
    have a := small r hr
    have b := Finset.abs_sum_le_sum_abs (fun k => O.row r k * n k) (Finset.range 3968)
    have c : |s| ≤ 2 ^ 20 := by
      have : s = (s - ∑ k ∈ Finset.range 3968, O.row r k * n k) + ∑ k ∈ Finset.range 3968, O.row r k * n k := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      norm_num; linarith
    obtain ⟨c1, c2⟩ := abs_le.mp c
    obtain ⟨d1, d2⟩ := rb_between (A := A) short_wide.neg short_wide c1 c2
    rw [e]; exact abs_le.mpr ⟨d1, d2⟩

end

/-! ### the next token -/

/-- **The next token in the machine's arithmetic.**  Let the machine columns behind the eleventh layer spell a token `t` that exists.  Then, whatever the original layers read from
their states and whatever the rules leave open, row `248320 + tokId t` scores at least 8,192 above each of the other 478,655 rows, and no score is larger than `2 ^ 20` in size. -/
theorem next_float (A : Arith) {txt : ℕ → ℕ} (W : TailQ txt) {y : Col} {t : Tok} (ht : Known t) (hy : Spells y t) :
    NextF A W y (248320 + tokId t) ∧ ∀ sc, ScoresF A W y sc → ∀ r, r < 478656 → |sc r| ≤ 2 ^ 20 := by
  have lt := tokId_lt ht
  obtain ⟨h1, h2⟩ := rowCode_range (rowCode_tok ht)
  have key : ∀ sc, ScoresF A W y sc → 163840 ≤ sc (248320 + tokId t) ∧ (∀ r, r < 478656 → r ≠ 248320 + tokId t → sc r ≤ 155648) ∧ ∀ r, r < 478656 → |sc r| ≤ 2 ^ 20 := by
    rintro sc ⟨x, n, hp, hn, hs⟩
    have hx := AllGo.same hy W.layers W.muted (fun _ _ => rfl) hp
    refine score_bounds W.stored hy hx hn hs (by omega) h1 h2 (rowCode_tok ht) fun r hr hne c hc => ?_
    obtain ⟨a, b⟩ := rowCode_range hc
    refine ⟨a, b, fun e => ?_⟩
    subst e
    rcases rowCode_cases hc with ⟨_, h3, _⟩ | ⟨_, _, h3⟩
    · have := ht.1; omega
    · exact hne h3
  refine ⟨⟨by omega, fun sc h r hr hne => ?_⟩, fun sc h => (key sc h).2.2⟩
  obtain ⟨a, b, _⟩ := key sc h
  have := b r hr hne
  linarith

/-- The same at a position of a run of the eleven layers: `y l` is the stream of the machine columns before part `l`, which starts with the vocabulary row of a machine token `t₀`, and
the last part tells a token `t` that exists. -/
theorem position_float (A : Arith) (D : DataOk) {txt : ℕ → ℕ} (W : TailQ txt) {t₀ : Tok} (h₀ : Known t₀) {y : ℕ → Col} (E : Early (rowCol txt (248320 + tokId t₀)) y) {o : Prop}
    [Decidable o] (ho : sig T0 y 1 ownerId = B o) {t : Tok} (T : Tells (sig T0 y 1) t) (ht : Known t) :
    NextF A W (y 23) (248320 + tokId t) ∧ ∀ sc, ScoresF A W (y 23) sc → ∀ r, r < 478656 → |sc r| ≤ 2 ^ 20 := by
  have lt := tokId_lt h₀
  have base := rowBase_vrow txt (r := 248320 + tokId t₀) (by omega)
  have H := tok_holds D E base 22 (by norm_num) le_rfl
  have H1 := tok_holds D E base 1 le_rfl (by norm_num)
  have val : ∀ v, 0 < v → v < 286 → sig T0 y 1 v = feat t₀ v := by
    intro v h0 h1
    obtain ⟨a, b⟩ := slot_tok v h0 h1
    have := H1.col (T0.slot v) b
    rw [a, E.emb, row_tok txt h₀ h0 h1] at this
    exact this.symm
  refine next_float A W ht (spells_of H (by simp [sig]) (E.ff 22 (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ ?_ ho T)
  · unfold isText; rw [ev_dim, val 153 (by norm_num) (by norm_num)]; simp [feat]
  · unfold muF; rw [ev_dim, val 154 (by norm_num) (by norm_num)]; simp [feat]
  · show sig T0 y 1 155 = -1
    rw [val 155 (by norm_num) (by norm_num)]; simp [feat]

end Chip
