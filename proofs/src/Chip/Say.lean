/-
Chip.Say: the next token.  Behind the machine's eleven layers stand the 32 layers of the original model, the last norm, and the output head, which scores all
478,656 rows of the vocabulary.  At a machine token the original layers add nothing, and the row of the token that the code columns spell wins.

What is exact here: every sum and product; the factor of a norm is the real number `1 / sqrt (mean of the squares + 10^-6)`.  Of the two functions that shut a
layer (SiLU in a recurrent layer, the sigmoid in a full attention layer) only this is used: they give 0 for every number up to -512.

The facts about the published file that are used, all of them compared with the eight weight files number by number:
1. In each of the 32 original layers (11 to 42) the 4,096 gate rows (`in_proj_z.weight` of a recurrent layer, the second half of the rows of each head in
   `q_proj.weight` of a full attention layer) hold -16.25 in column 2776 and 0 in the other 1,407 machine columns; `input_layernorm.weight` holds 0 in column 2776;
   the 9,216 rows of `gate_proj.weight` and those of `up_proj.weight` hold 0 in all machine columns.  (`Muted`)
2. The last norm (`norm.weight`) holds 2^20 in the 21 code columns, 2^60 in the column of the marker and -1 in every other machine column; the 478,656 rows of
   `embed_tokens.weight`, which is also the output head, hold in the machine columns what `Chip.Rows` says.  (`Stored`)
3. The rows of the machine's tokens hold 0 in the 2,560 original columns, and the machine's own eleven layers neither write nor read an original column.  So the
   stream behind them is 0 there at every machine token.  (`behind`)
-/
import Chip.Rows
import Chip.ExitCheck
import Chip.Pick

open scoped BigOperators

namespace Chip

open M (Tok)

/-! ### the definitions -/

/-- the whole residual stream at one position: 2,560 columns of the original model, then the 1,408 columns of the machine -/
abbrev Stream := ℕ → ℝ

/-- the stream at a machine token behind the machine's last layer: 0 in the original columns, `y` in the machine columns -/
def behind (y : Col) : Stream := fun k => if k < 2560 then 0 else ((y (k - 2560) : ℚ) : ℝ)

/-- `n` is the factor by which the root-mean-square norm multiplies the stream `x` -/
def NormOf (x : Stream) (n : ℝ) : Prop := 0 < n ∧ n ^ 2 * ((∑ k ∈ Finset.range 3968, x k ^ 2) / 3968 + 1 / 10 ^ 6) = 1

/-- the function gives 0 for every number up to -512 -/
def Shuts (f : ℝ → ℝ) : Prop := ∀ y, y ≤ -512 → f y = 0

/-- The stored numbers of one original layer that matter at one position.  `gate` has a row for each of the 4,096 numbers that the layer's reading part gives:
`in_proj_z.weight` of a recurrent layer, the second half of the rows of each head in `q_proj.weight` of a full attention layer.  `out` is `out_proj.weight` or
`o_proj.weight`.  Rows come first, columns of the stream second; for `out` and `down` the column of the stream comes first. -/
structure Layer where
  gain1 : ℕ → ℝ
  gate : ℕ → ℕ → ℝ
  out : ℕ → ℕ → ℝ
  gain2 : ℕ → ℝ
  ffGate : ℕ → ℕ → ℝ
  ffUp : ℕ → ℕ → ℝ
  down : ℕ → ℕ → ℝ

/-- row `w` of a matrix times the normed stream: factor `n`, gains `1 + g` -/
def times (w g : ℕ → ℝ) (n : ℝ) (x : Stream) : ℝ := ∑ k ∈ Finset.range 3968, w k * ((1 + g k) * (n * x k))

/-- One layer at one position takes the stream `x` to `y`.  `m` is what the layer reads from its state (or from the keys and values of all positions): any numbers.
Each of them is multiplied by the gate `f` before it is added to the stream; then the feed-forward part follows, with the SiLU `g`. -/
def Passes (L : Layer) (f g : ℝ → ℝ) (x y : Stream) : Prop :=
  ∃ (n₁ n₂ : ℝ) (m : ℕ → ℝ) (h : Stream), NormOf x n₁ ∧ NormOf h n₂ ∧
    (∀ k, k < 3968 → h k = x k + ∑ i ∈ Finset.range 4096, L.out k i * (m i * f (times (L.gate i) L.gain1 n₁ x))) ∧
    (∀ k, k < 3968 → y k = h k + ∑ i ∈ Finset.range 9216, L.down k i * (g (times (L.ffGate i) L.gain2 n₂ h) * times (L.ffUp i) L.gain2 n₂ h))

/-- The numbers that shut a layer at a machine token: the gate reads the machine columns only through column 2776, where a machine token holds 1, with the
weight -16.25; the feed-forward part reads no machine column. -/
structure Muted (L : Layer) : Prop where
  gain : L.gain1 2776 = 0
  gate : ∀ i, i < 4096 → ∀ s, s < 1408 → L.gate i (2560 + s) = if s = 216 then -65 / 4 else 0
  ffGate : ∀ i, i < 9216 → ∀ s, s < 1408 → L.ffGate i (2560 + s) = 0
  ffUp : ∀ i, i < 9216 → ∀ s, s < 1408 → L.ffUp i (2560 + s) = 0

/-- the last norm and the output head; the head is the embedding table itself -/
structure Out where
  gain : ℕ → ℝ
  row : ℕ → ℕ → ℝ

/-- the score of vocabulary row `r` -/
def score (O : Out) (n : ℝ) (x : Stream) (r : ℕ) : ℝ := times (O.row r) O.gain n x

/-- the stored numbers in the machine columns: the last norm shows the head the 21 code columns with the gain 2^20 and the marker with the gain 2^60 and hides all
others; the rows are those of `Chip.Rows` -/
structure Stored (txt : ℕ → ℕ) (O : Out) : Prop where
  gain : ∀ s, s < 1408 → O.gain (2560 + s) = if 194 ≤ s ∧ s < 215 then 2 ^ 20 else if s = 217 then 2 ^ 60 else -1
  row : ∀ r, r < 478656 → ∀ s, s < 1408 → O.row r (2560 + s) = ((val16 (vrow txt r s) : ℚ) : ℝ)

/-- the machine columns behind the machine's last layer at a machine token, when the machine says `t` -/
structure Spells (y : Col) (t : Tok) : Prop where
  code : ∀ i, i < 21 → y (194 + i) = (2 * B (codeBit t.fam t.pay i = true) - 1) / 2 ^ 20
  own : y 216 = 1
  rest : ∀ s, ¬(194 ≤ s ∧ s < 215) → s ≠ 216 → y s = 0

/-- one layer after the other, each with its own two functions -/
def PassAll : List (Layer × (ℝ → ℝ) × (ℝ → ℝ)) → Stream → Stream → Prop
  | [], x, y => ∀ k, k < 3968 → y k = x k
  | (L, f, g) :: Ls, x, y => ∃ z, Passes L f g x z ∧ PassAll Ls z y

/-! ### sums over the columns -/

/-- a matrix row times the stream behind the machine meets only the machine columns -/
theorem times_behind {x : Stream} {y : Col} (hx : ∀ k, k < 3968 → x k = behind y k) (w g : ℕ → ℝ) (n : ℝ) :
    times w g n x = ∑ s ∈ Finset.range 1408, w (2560 + s) * ((1 + g (2560 + s)) * (n * ((y s : ℚ) : ℝ))) := by
  unfold times
  rw [show 3968 = 2560 + 1408 from rfl, Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
  · apply Finset.sum_congr rfl
    intro s hs
    have := Finset.mem_range.mp hs
    rw [hx _ (by omega)]
    unfold behind
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  · intro k hk
    have := Finset.mem_range.mp hk
    rw [hx _ (by omega)]
    unfold behind
    rw [ite_eq_left (by omega)]; ring

/-- a sum over the machine columns of a function that is 0 outside of the code columns and of column 216 -/
theorem sum_machine (F : ℕ → ℝ) (h : ∀ s, ¬(194 ≤ s ∧ s < 215) → s ≠ 216 → F s = 0) :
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

section
variable {x : Stream} {y : Col} {t : Tok} (hy : Spells y t) (hx : ∀ k, k < 3968 → x k = behind y k)
include hy

/-- a code column holds 2^-20 or its negative -/
theorem Spells.sq (i : ℕ) (hi : i < 21) : ((y (194 + i) : ℚ) : ℝ) ^ 2 = 1 / 2 ^ 40 := by
  rw [hy.code i hi]
  by_cases h : codeBit t.fam t.pay i = true
  · rw [B_true h]; push_cast; norm_num
  · rw [B_false h]; push_cast; norm_num

include hx

/-- the factor of the norm at a machine token is at least 62 -/
theorem Spells.norm {n : ℝ} (hn : NormOf x n) : 62 ≤ n := by
  obtain ⟨h0, h⟩ := hn
  have e : ∑ k ∈ Finset.range 3968, x k ^ 2 = 21 / 2 ^ 40 + 1 := by
    rw [show 3968 = 2560 + 1408 from rfl, Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
    · have : ∀ s ∈ Finset.range 1408, x (2560 + s) ^ 2 = ((y s : ℚ) : ℝ) ^ 2 := by
        intro s hs
        have := Finset.mem_range.mp hs
        rw [hx _ (by omega)]
        unfold behind
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rw [Finset.sum_congr rfl this, sum_machine (fun s => ((y s : ℚ) : ℝ) ^ 2) fun s h1 h2 => by rw [hy.rest s h1 h2]; norm_num]
      rw [Finset.sum_congr rfl fun i hi => hy.sq i (Finset.mem_range.mp hi), hy.own]
      norm_num
    · intro k hk
      have := Finset.mem_range.mp hk
      rw [hx _ (by omega)]
      unfold behind
      rw [ite_eq_left (by omega)]; norm_num
  rw [e] at h
  by_contra hlt
  have hlt : n < 62 := not_le.mp hlt
  have h2 : n ^ 2 < 62 ^ 2 := by nlinarith
  have h3 : ((21 : ℝ) / 2 ^ 40 + 1) / 3968 + 1 / 10 ^ 6 < 1 / 62 ^ 2 := by norm_num
  have h4 : (0 : ℝ) < ((21 : ℝ) / 2 ^ 40 + 1) / 3968 + 1 / 10 ^ 6 := by norm_num
  nlinarith

/-- every one of the 4,096 gates of a muted layer is exactly 0 at a machine token: its number is `-16.25 n`, which is below -1007 -/
theorem Spells.gates {L : Layer} (hL : Muted L) {f : ℝ → ℝ} (hf : Shuts f) {n : ℝ} (hn : NormOf x n) :
    ∀ i, i < 4096 → times (L.gate i) L.gain1 n x = -65 / 4 * n ∧ f (times (L.gate i) L.gain1 n x) = 0 := by
  have low := hy.norm hx hn
  intro i hi
  have e : times (L.gate i) L.gain1 n x = -65 / 4 * n := by
    rw [times_behind hx, Finset.sum_eq_single 216]
    · rw [hL.gate i hi 216 (by norm_num), ite_eq_left rfl, show 2560 + 216 = 2776 from rfl, hL.gain, hy.own]
      push_cast; ring
    · intro s hs hne
      rw [hL.gate i hi s (Finset.mem_range.mp hs), ite_eq_right hne]; ring
    · intro hh; exact absurd (Finset.mem_range.mpr (by norm_num)) hh
  exact ⟨e, hf _ (by rw [e]; linarith)⟩

omit hy in
/-- both rows of each of the 9,216 units of its feed-forward part give exactly 0 -/
theorem ff_zero {L : Layer} (hL : Muted L) (n : ℝ) :
    ∀ i, i < 9216 → times (L.ffGate i) L.gain2 n x = 0 ∧ times (L.ffUp i) L.gain2 n x = 0 := by
  intro i hi
  constructor
  · rw [times_behind hx]
    exact Finset.sum_eq_zero fun s hs => by rw [hL.ffGate i hi s (Finset.mem_range.mp hs)]; ring
  · rw [times_behind hx]
    exact Finset.sum_eq_zero fun s hs => by rw [hL.ffUp i hi s (Finset.mem_range.mp hs)]; ring

/-- So a muted layer adds nothing at a machine token, whatever its state, its keys and its values are: every product that it adds has a factor 0. -/
theorem Spells.layer {L : Layer} (hL : Muted L) {f g : ℝ → ℝ} (hf : Shuts f) {z : Stream} (hp : Passes L f g x z) : ∀ k, k < 3968 → z k = behind y k := by
  obtain ⟨n₁, n₂, m, h, hn₁, _, h1, h2⟩ := hp
  have hh : ∀ k, k < 3968 → h k = behind y k := by
    intro k hk
    rw [h1 k hk, Finset.sum_eq_zero, add_zero, hx k hk]
    intro i hi
    rw [(hy.gates hx hL hf hn₁ i (Finset.mem_range.mp hi)).2]; ring
  intro k hk
  rw [h2 k hk, Finset.sum_eq_zero, add_zero, hh k hk]
  intro i hi
  rw [(ff_zero hh hL n₂ i (Finset.mem_range.mp hi)).2]; ring

end

/-- all original layers together add nothing at a machine token -/
theorem Spells.layers {y : Col} {t : Tok} (hy : Spells y t) (Ls : List (Layer × (ℝ → ℝ) × (ℝ → ℝ))) (hL : ∀ l ∈ Ls, Muted l.1 ∧ Shuts l.2.1) {x z : Stream}
    (hx : ∀ k, k < 3968 → x k = behind y k) (hp : PassAll Ls x z) : ∀ k, k < 3968 → z k = behind y k := by
  induction Ls generalizing x with
  | nil => intro k hk; rw [hp k hk, hx k hk]
  | cons l Ls ih =>
    obtain ⟨L, f, g⟩ := l
    obtain ⟨w, h1, h2⟩ := hp
    have hl := hL (L, f, g) List.mem_cons_self
    exact ih (fun l hl => hL l (List.mem_cons_of_mem _ hl)) (hy.layer hx hl.1 hl.2 h1) h2

/-! ### the code of a row -/

/-- the code that a row of the vocabulary holds, as family and payload (family 20 for a printable text token); none for the other text tokens and for the
unused rows -/
def rowCode (r : ℕ) : Option Tok :=
  if 478644 ≤ r then none else if r < 248320 then (echo r).map fun p => ⟨20, p⟩ else some (tokOf (r - 248320))

theorem code_own : ∀ i, i < 21 → T0.own 1 (194 + i) = 132 + i := by decide +kernel

/-- the stored pattern in a code column -/
theorem vrow_code (txt : ℕ → ℕ) (r i : ℕ) (hi : i < 21) : vrow txt r (194 + i) =
    if 478644 ≤ r then 0 else if r < 248320 then textPat txt r (132 + i) else chipPat (tokOf (r - 248320)) (132 + i) := by
  have h := code_own i hi
  unfold vrow
  generalize T0.own 1 (194 + i) = v at h
  subst h
  by_cases h1 : 478644 ≤ r
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (show ¬194 + i < 62 by omega)]
    exact ite_eq_right (by omega)

/-- the code columns of a row hold 128 for a set bit, -128 for a clear one, and 0 if the row has no code -/
theorem val_code (txt : ℕ → ℕ) (r i : ℕ) (hi : i < 21) : val16 (vrow txt r (194 + i)) =
    match rowCode r with | none => 0 | some c => 128 * (2 * B (codeBit c.fam c.pay i = true) - 1) := by
  rw [vrow_code txt r i hi]
  unfold rowCode
  generalize tokOf (r - 248320) = t
  by_cases h1 : 478644 ≤ r
  · rw [ite_eq_left h1, ite_eq_left h1, val_zero]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : r < 248320
    · rw [ite_eq_left h2, ite_eq_left h2, val_echo txt r i hi]
      generalize echo r = e
      cases e <;> rfl
    · rw [ite_eq_right h2, ite_eq_right h2, val_chip, feat_code _ i hi]

/-- two codes that agree in all 21 bits are equal -/
theorem code_ext {f p f' p' : ℕ} (hf : f < 32) (hp : p < 65536) (hf' : f' < 32) (hp' : p' < 65536)
    (h : ∀ i, i < 21 → codeBit f p i = codeBit f' p' i) : f = f' ∧ p = p' := by
  have big : ∀ {a n i : ℕ}, a < 2 ^ n → n ≤ i → a.testBit i = false := fun h1 h2 =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2))
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 5
    · have := h i (by omega); simpa [codeBit, hi] using this
    · rw [big (n := 5) hf (by omega), big (n := 5) hf' (by omega)]
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 16
    · have := h (5 + i) (by omega); simpa [codeBit] using this
    · rw [big (n := 16) hp (by omega), big (n := 16) hp' (by omega)]

/-- the agreement of two codes: 21 if they are equal, at most 19 if not -/
theorem agree {a b : ℕ → Prop} [DecidablePred a] [DecidablePred b] (h : ¬∀ i, i < 21 → (a i ↔ b i)) :
    ∑ i ∈ Finset.range 21, (2 * B (a i) - 1) * (2 * B (b i) - 1) ≤ 19 := by
  push Not at h
  obtain ⟨j, hj, hne⟩ := h
  have one : ∀ i, (2 * B (a i) - 1) * (2 * B (b i) - 1) ≤ 1 := by
    intro i; by_cases h1 : a i <;> by_cases h2 : b i <;> norm_num [B, h1, h2]
  have neg1 : (2 * B (a j) - 1) * (2 * B (b j) - 1) = -1 := by
    rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [B_true h1, B_false h2]; norm_num
    · rw [B_false h1, B_true h2]; norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj), neg1]
  have : ∑ i ∈ (Finset.range 21).erase j, (2 * B (a i) - 1) * (2 * B (b i) - 1) ≤ ∑ i ∈ (Finset.range 21).erase j, (1 : ℚ) :=
    Finset.sum_le_sum fun i _ => one i
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range] at this
  norm_num at this ⊢
  linarith

/-! ### the scores -/

/-- the common size of the 21 code columns behind the last norm: each of them holds this number or its negative -/
noncomputable def size (n : ℝ) : ℝ := (1 + 2 ^ 20) * n / 2 ^ 20

section
variable {txt : ℕ → ℕ} {O : Out} (hO : Stored txt O) {x : Stream} {y : Col} {t : Tok} (hy : Spells y t) (hx : ∀ k, k < 3968 → x k = behind y k)
include hO hy

/-- behind the last norm the code columns have one common size, and every other column that the head sees holds 0 -/
theorem normed_code (n : ℝ) :
    (∀ i, i < 21 → (1 + O.gain (2560 + (194 + i))) * (n * ((y (194 + i) : ℚ) : ℝ)) = size n * ((2 * B (codeBit t.fam t.pay i = true) - 1 : ℚ) : ℝ)) ∧
      ∀ s, s < 1408 → ¬(194 ≤ s ∧ s < 215) → (1 + O.gain (2560 + s)) * (n * ((y s : ℚ) : ℝ)) = 0 := by
  constructor
  · intro i hi
    rw [hO.gain _ (by omega), ite_eq_left (by omega), hy.code i hi]
    unfold size
    push_cast; ring
  · intro s hs h
    by_cases h6 : s = 216
    · rw [hO.gain s hs, ite_eq_right h, ite_eq_right (by omega)]; ring
    · rw [hy.rest s h h6]; push_cast; ring

include hx

/-- the score of a row: its agreement with the code of the token, counted in units of `128 * size n`; 0 for a row without a code -/
theorem score_row (n : ℝ) {r : ℕ} (hr : r < 478656) : score O n x r = (128 : ℝ) * size n *
    ((match rowCode r with
      | none => 0
      | some c => ∑ i ∈ Finset.range 21, (2 * B (codeBit c.fam c.pay i = true) - 1) * (2 * B (codeBit t.fam t.pay i = true) - 1) : ℚ) : ℝ) := by
  obtain ⟨c1, c2⟩ := normed_code hO hy n
  unfold score
  rw [times_behind hx, sum_machine (fun s => O.row r (2560 + s) * ((1 + O.gain (2560 + s)) * (n * ((y s : ℚ) : ℝ)))) fun s h1 h2 => ?_]
  · rw [c2 216 (by norm_num) (by omega), mul_zero, add_zero]
    have term : ∀ i ∈ Finset.range 21, O.row r (2560 + (194 + i)) * (((1 : ℝ) + O.gain (2560 + (194 + i))) * (n * ((y (194 + i) : ℚ) : ℝ))) =
        ((match rowCode r with | none => 0 | some c => 128 * (2 * B (codeBit c.fam c.pay i = true) - 1) : ℚ) : ℝ) *
          (size n * ((2 * B (codeBit t.fam t.pay i = true) - 1 : ℚ) : ℝ)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [c1 i hi', hO.row r hr _ (by omega), val_code txt r i hi']
    rw [Finset.sum_congr rfl term]
    cases rowCode r with
    | none => simp
    | some c =>
      simp only
      rw [Rat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      push_cast; ring
  · by_cases hs : s < 1408
    · rw [c2 s hs h1, mul_zero]
    · rw [hy.rest s h1 h2]; push_cast; ring

/-- The row whose code the columns spell wins against every row with another code or without one, by more than `256 n`. -/
theorem wins {n : ℝ} (hn : 0 < n) {r₀ : ℕ} (h0 : r₀ < 478656) (hf : t.fam < 32) (hp : t.pay < 65536) (h1 : rowCode r₀ = some t)
    (h2 : ∀ r, r < 478656 → r ≠ r₀ → ∀ c, rowCode r = some c → c.fam < 32 ∧ c.pay < 65536 ∧ c ≠ t) :
    ∀ r, r < 478656 → r ≠ r₀ → score O n x r + 256 * n < score O n x r₀ := by
  intro r hr hne
  have big : 256 * n < 128 * size n * 2 := by unfold size; nlinarith
  have pos : 0 < 128 * size n := by unfold size; positivity
  have top : score O n x r₀ = 128 * size n * 21 := by
    rw [score_row hO hy hx n h0, h1]
    simp only
    congr 1
    have : ∑ i ∈ Finset.range 21, (2 * B (codeBit t.fam t.pay i = true) - 1) * (2 * B (codeBit t.fam t.pay i = true) - 1) = 21 := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ)) fun i _ => by
        by_cases h : codeBit t.fam t.pay i = true
        · rw [B_true h]; norm_num
        · rw [B_false h]; norm_num]
      simp
    rw [this]; norm_num
  have low : score O n x r ≤ 128 * size n * 19 := by
    rw [score_row hO hy hx n hr]
    apply mul_le_mul_of_nonneg_left _ pos.le
    cases hc : rowCode r with
    | none => norm_num
    | some c =>
      obtain ⟨a, b, d⟩ := h2 r hr hne c hc
      have : ∑ i ∈ Finset.range 21, (2 * B (codeBit c.fam c.pay i = true) - 1) * (2 * B (codeBit t.fam t.pay i = true) - 1) ≤ 19 := by
        apply agree
        intro hh
        apply d
        obtain ⟨e1, e2⟩ := code_ext a b hf hp fun i hi => by
          have := hh i hi
          cases h1 : codeBit c.fam c.pay i <;> cases h2 : codeBit t.fam t.pay i <;> simp_all
        obtain ⟨cf, cp⟩ := c
        obtain ⟨tf, tp⟩ := t
        simp only at e1 e2
        rw [e1, e2]
      simp only
      exact_mod_cast this
  rw [top]
  linarith

end

/-! ### only one row has the code of a token -/

theorem echo_lt {q p : ℕ} (h : echo q = some p) : p < 260 := by
  unfold echo at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

/-- no two text tokens stand for the same byte -/
theorem echo_inj {q q' p : ℕ} (h : echo q = some p) (h' : echo q' = some p) : q = q' := by
  unfold echo at h h'
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> split_ifs at h' <;> simp only [Option.some.injEq] at h' <;> omega

/-- the code of a row: of a text token (family 20), or of a machine token -/
theorem rowCode_cases {r : ℕ} {c : Tok} (h : rowCode r = some c) :
    (r < 248320 ∧ c.fam = 20 ∧ echo r = some c.pay) ∨ (248320 ≤ r ∧ Known c ∧ r = 248320 + tokId c) := by
  unfold rowCode at h
  by_cases h1 : 478644 ≤ r
  · rw [ite_eq_left h1] at h; simp at h
  · rw [ite_eq_right h1] at h
    by_cases h2 : r < 248320
    · rw [ite_eq_left h2] at h
      left
      cases he : echo r with
      | none => rw [he] at h; simp at h
      | some p =>
        rw [he] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨h2, rfl, rfl⟩
    · rw [ite_eq_right h2] at h
      right
      obtain ⟨k, e⟩ := tokOf_known (i := r - 248320) (by omega)
      simp only [Option.some.injEq] at h
      rw [h] at k e
      exact ⟨by omega, k, by omega⟩

theorem rowCode_tok {t : Tok} (h : Known t) : rowCode (248320 + tokId t) = some t := by
  have := tokId_lt h
  unfold rowCode
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left, tokOf_tokId h]

theorem rowCode_range {r : ℕ} {c : Tok} (h : rowCode r = some c) : c.fam < 32 ∧ c.pay < 65536 := by
  rcases rowCode_cases h with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩
  · have := echo_lt h2; omega
  · have := famSize_le _ h1.1
    exact ⟨by have := h1.1; omega, lt_of_lt_of_le h1.2 this⟩

/-! ### the next token -/

/-- The next token.  Let the machine columns behind the machine's last layer spell a token `t` of the machine, and let the original columns be 0.  Then behind
any muted layers and the last norm, vocabulary row `248320 + tokId t`, the row of `t`, has a greater score than each of the other 478,655 rows, by more than
`256 n`, where `n ≥ 62` is the factor of the last norm. -/
theorem next_token {txt : ℕ → ℕ} {O : Out} (hO : Stored txt O) {Ls : List (Layer × (ℝ → ℝ) × (ℝ → ℝ))} (hL : ∀ l ∈ Ls, Muted l.1 ∧ Shuts l.2.1) {y : Col} {t : Tok}
    (ht : Known t) (hy : Spells y t) {x : Stream} (hp : PassAll Ls (behind y) x) {n : ℝ} (hn : NormOf x n) :
    62 ≤ n ∧ ∀ r, r < 478656 → r ≠ 248320 + tokId t → score O n x r + 256 * n < score O n x (248320 + tokId t) := by
  have hx := hy.layers Ls hL (fun _ _ => rfl) hp
  have lt := tokId_lt ht
  obtain ⟨h1, h2⟩ := rowCode_range (rowCode_tok ht)
  refine ⟨hy.norm hx hn, wins hO hy hx hn.1 (by omega) h1 h2 (rowCode_tok ht) fun r hr hne c hc => ?_⟩
  obtain ⟨a, b⟩ := rowCode_range hc
  refine ⟨a, b, fun e => ?_⟩
  subst e
  rcases rowCode_cases hc with ⟨_, h3, _⟩ | ⟨_, _, h3⟩
  · have := ht.1; omega
  · exact hne h3

/-- The same when the machine repeats a printed byte as a text token: the row of the text token that stands for the byte wins. -/
theorem next_echo {txt : ℕ → ℕ} {O : Out} (hO : Stored txt O) {Ls : List (Layer × (ℝ → ℝ) × (ℝ → ℝ))} (hL : ∀ l ∈ Ls, Muted l.1 ∧ Shuts l.2.1) {y : Col} {p q : ℕ}
    (hq : q < 248320) (he : echo q = some p) (hy : Spells y ⟨20, p⟩) {x : Stream} (hp : PassAll Ls (behind y) x) {n : ℝ} (hn : NormOf x n) :
    62 ≤ n ∧ ∀ r, r < 478656 → r ≠ q → score O n x r + 256 * n < score O n x q := by
  have hx := hy.layers Ls hL (fun _ _ => rfl) hp
  have hr : rowCode q = some ⟨20, p⟩ := by
    unfold rowCode; rw [ite_eq_right (by omega), ite_eq_left hq, he]; rfl
  obtain ⟨h1, h2⟩ := rowCode_range hr
  refine ⟨hy.norm hx hn, wins hO hy hx hn.1 (by omega) h1 h2 hr fun r hr hne c hc => ?_⟩
  obtain ⟨a, b⟩ := rowCode_range hc
  refine ⟨a, b, fun e => ?_⟩
  subst e
  rcases rowCode_cases hc with ⟨_, _, h3⟩ | ⟨_, h3, _⟩
  · exact hne (echo_inj h3 he)
  · have := h3.1; simp at this

/-! ### from the machine's last feed-forward part to the next token -/

/-- Behind the last feed-forward part of the machine the columns spell the token that the units of this part tell, at every machine token: there the mark of a
text token is 0, the token's own mark is 1 and the marker stands at -1. -/
theorem spells_of {x y : Col} {σ : Val} (H : Holds (T0.own 22) x σ) (z : σ 4095 = 0) (hy : ∀ s, y s = x s + rawMlp (ff 22) x s) (h1 : ev σ isText = 0)
    (h2 : ev σ muF = 1) (h3 : σ tauId = -1) {o : Prop} [Decidable o] (ho : σ ownerId = B o) {t : Tok} (T : Tells σ t) : Spells y t := by
  obtain ⟨c, mu, tau, rest⟩ := exit_columns H z hy
  refine ⟨fun i hi => by rw [c i hi]; exact T i hi, ?_, fun s h h6 => ?_⟩
  · rw [mu]; unfold muF at h2; rwa [ev_dim] at h2
  · by_cases h7 : s = 217
    · subst h7
      rw [tau, exit_tau H.one (t := False) ho (by rw [h1, B_false id]), h2, h3, B_false fun h => h.2]; ring
    · apply rest
      unfold keepCol
      have a : (Nat.ble 194 s && Nat.ble s 214) = false := by
        cases hb : (Nat.ble 194 s && Nat.ble s 214)
        · rfl
        · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb; omega
      have b : Nat.beq s 216 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h6
      have d : Nat.beq s 217 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h7
      rw [a, b, d]; rfl

/-- What the language model says next at a machine token.  `x` is the stream before the machine's last feed-forward part (part 22) and `y` the stream behind it, in
the machine columns; the original columns are 0.  If the units of this part tell token `t`, then after the 32 original layers, the last norm and the output head the
row of `t` has the strictly greatest score of all 478,656 rows. -/
theorem says_next {x y : Col} {σ : Val} (H : Holds (T0.own 22) x σ) (z : σ 4095 = 0) (hy : ∀ s, y s = x s + rawMlp (ff 22) x s) (h1 : ev σ isText = 0)
    (h2 : ev σ muF = 1) (h3 : σ tauId = -1) {o : Prop} [Decidable o] (ho : σ ownerId = B o) {t : Tok} (T : Tells σ t) (ht : Known t) {txt : ℕ → ℕ} {O : Out}
    (hO : Stored txt O) {Ls : List (Layer × (ℝ → ℝ) × (ℝ → ℝ))} (hL : ∀ l ∈ Ls, Muted l.1 ∧ Shuts l.2.1) {w : Stream} (hp : PassAll Ls (behind y) w) {n : ℝ}
    (hn : NormOf w n) : 62 ≤ n ∧ ∀ r, r < 478656 → r ≠ 248320 + tokId t → score O n w r + 256 * n < score O n w (248320 + tokId t) :=
  next_token hO hL ht (spells_of H z hy h1 h2 h3 ho T) hp hn

/-! ### the hypotheses can be met -/

/-- every stream has exactly one norm factor -/
theorem norm_exists (x : Stream) : ∃ n, NormOf x n := by
  have h : 0 < (∑ k ∈ Finset.range 3968, x k ^ 2) / 3968 + 1 / 10 ^ 6 := by
    have h1 : 0 ≤ ∑ k ∈ Finset.range 3968, x k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have h2 := div_nonneg h1 (show (0 : ℝ) ≤ 3968 by norm_num)
    have h3 : (0 : ℝ) < 1 / 10 ^ 6 := by norm_num
    linarith
  unfold NormOf
  generalize (∑ k ∈ Finset.range 3968, x k ^ 2) / 3968 + 1 / 10 ^ 6 = S at h
  refine ⟨(√S)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr h), ?_⟩
  rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
theorem norm_unique {x : Stream} {n m : ℝ} (h : NormOf x n) (h' : NormOf x m) : n = m := by
  obtain ⟨a, b⟩ := h
  obtain ⟨a', b'⟩ := h'
  generalize (∑ k ∈ Finset.range 3968, x k ^ 2) / 3968 + 1 / 10 ^ 6 = S at b b'
  have hS0 : S ≠ 0 := fun h => by rw [h] at b; norm_num at b
  have : n ^ 2 = m ^ 2 := mul_right_cancel₀ hS0 (b.trans b'.symm)
  exact (sq_eq_sq₀ a.le a'.le).mp this

/-- every layer takes every stream to some stream -/
theorem passes_exists (L : Layer) (f g : ℝ → ℝ) (x : Stream) : ∃ y, Passes L f g x y := by
  obtain ⟨n₁, h1⟩ := norm_exists x
  obtain ⟨n₂, h2⟩ := norm_exists fun k => x k + ∑ i ∈ Finset.range 4096, L.out k i * (0 * f (times (L.gate i) L.gain1 n₁ x))
  exact ⟨_, n₁, n₂, fun _ => 0, _, h1, h2, fun _ _ => rfl, fun _ _ => rfl⟩
theorem passAll_exists (Ls : List (Layer × (ℝ → ℝ) × (ℝ → ℝ))) (x : Stream) : ∃ y, PassAll Ls x y := by
  induction Ls generalizing x with
  | nil => exact ⟨x, fun _ _ => rfl⟩
  | cons l Ls ih =>
    obtain ⟨L, f, g⟩ := l
    obtain ⟨z, hz⟩ := passes_exists L f g x
    obtain ⟨y, hy⟩ := ih z
    exact ⟨y, z, hz, hy⟩

/-- the two functions of the exact arithmetic of the machine's own layers shut a layer -/
theorem shuts_relu : Shuts fun y => max y 0 := fun y h => max_eq_right (by linarith)
theorem shuts_gate : Shuts fun y => if 0 < y then 1 else 0 := fun y h => ite_eq_right (by linarith)

/-- some columns spell a given token -/
theorem spells_exists (t : Tok) : ∃ y, Spells y t := by
  refine ⟨fun s => if 194 ≤ s ∧ s < 215 then (2 * B (codeBit t.fam t.pay (s - 194) = true) - 1) / 2 ^ 20 else if s = 216 then 1 else 0, ?_, ?_, ?_⟩
  · intro i hi
    simp only [show 194 ≤ 194 + i ∧ 194 + i < 215 by omega, and_self, ite_true, Nat.add_sub_cancel_left]
  · simp only [show ¬(194 ≤ 216 ∧ 216 < 215) by omega, ite_false, ite_true]
  · intro s h1 h2
    simp only [h1, h2, ite_false]

/-- some head holds the stored numbers -/
theorem stored_exists (txt : ℕ → ℕ) : ∃ O, Stored txt O := by
  refine ⟨⟨fun k => (fun s : ℕ => if 194 ≤ s ∧ s < 215 then 2 ^ 20 else if s = 217 then 2 ^ 60 else -1) (k - 2560),
    fun r k => ((val16 (vrow txt r (k - 2560)) : ℚ) : ℝ)⟩, fun s _ => ?_, fun r _ s _ => ?_⟩
  · simp only [Nat.add_sub_cancel_left]
  · simp only [Nat.add_sub_cancel_left]

/-- some layer is muted -/
theorem muted_exists : ∃ L, Muted L := by
  refine ⟨⟨fun _ => 0, fun _ k => (fun s : ℕ => if s = 216 then -65 / 4 else 0) (k - 2560), fun _ _ => 1, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 1⟩, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro i _ s _; simp only [Nat.add_sub_cancel_left]
  · intro i _ s _; rfl
  · intro i _ s _; rfl

/-- The hypotheses of `next_token` can be met for every token of the machine: there are 32 muted layers, a head with the stored numbers, and a stream that spells the
token, and they lead to a last stream with a norm factor. -/
theorem next_token_meets (txt : ℕ → ℕ) (t : Tok) : ∃ (O : Out) (Ls : List (Layer × (ℝ → ℝ) × (ℝ → ℝ))) (y : Col) (x : Stream) (n : ℝ),
    Stored txt O ∧ Ls.length = 32 ∧ (∀ l ∈ Ls, Muted l.1 ∧ Shuts l.2.1) ∧ Spells y t ∧ PassAll Ls (behind y) x ∧ NormOf x n := by
  obtain ⟨L, hL⟩ := muted_exists
  obtain ⟨O, hO⟩ := stored_exists txt
  obtain ⟨y, hy⟩ := spells_exists t
  obtain ⟨x, hx⟩ := passAll_exists (List.replicate 32 (L, (fun y : ℝ => max y 0), fun y : ℝ => max y 0)) (behind y)
  obtain ⟨n, hn⟩ := norm_exists x
  exact ⟨O, _, y, x, n, hO, List.length_replicate, fun l hl => by rw [List.eq_of_mem_replicate hl]; exact ⟨hL, shuts_relu⟩, hy, hx, hn⟩

end Chip
