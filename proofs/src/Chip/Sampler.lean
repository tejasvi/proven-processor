/-
Chip.Sampler: a sampler can only take the token that the machine tells.  The rules about the sampler's arithmetic are those of our earlier paper (S1 to S7), said here for rational
numbers, which all finite floating-point numbers are.  At the end: numbers that follow all these rules exist.
-/
import Chip.FloatSay

open scoped BigOperators

namespace Chip

open M (Tok)

/-! ### the sampler -/

/-- **The sampler's arithmetic** on the scores of the vocabulary: what its 32-bit operations return (any functions; the rules below say what is assumed).
* `arg θ y t`: the argument of the exponential for token `t`, `(y t - max y) / θ`, computed in one of the usual ways, with its roundings;
* `exp x`: the exponential;
* `norm e t`: `e t` divided by the sum of all `e`, in any order of the sum. -/
structure Sampler where
  arg : ℚ → (ℕ → ℚ) → ℕ → ℚ
  exp : ℚ → ℚ
  norm : (ℕ → ℚ) → ℕ → ℚ

/-- the probabilities at the temperature `θ` from the scores `z` -/
def Sampler.probs (S : Sampler) (θ : ℚ) (z : ℕ → ℚ) : ℕ → ℚ := S.norm fun t => S.exp (S.arg θ z t)

/-- the temperatures of the claim: from `2 ^ -16` to `T0` (smaller ones count as greedy decoding) -/
def Temp (T0 θ : ℚ) : Prop := 1 / 2 ^ 16 ≤ θ ∧ θ ≤ T0

/-- scores of the size the rules speak about: at most `2 ^ 20` -/
def Modest (V : ℕ) (y : ℕ → ℚ) : Prop := ∀ t, t < V → |y t| ≤ 2 ^ 20

/-- **The sampler rules** for a vocabulary of `V` tokens and temperatures up to `T0`: (S1) to (S3) the arguments, (S4) to (S6) the exponential, (S7) the normalisation. -/
structure SamplerRules (S : Sampler) (V : ℕ) (T0 : ℚ) : Prop where
  /-- (S1) a token with the largest score gets the argument 0 -/
  arg_top : ∀ θ y w, Temp T0 θ → Modest V y → w < V → (∀ t, t < V → y t ≤ y w) → S.arg θ y w = 0
  /-- (S2) every argument is at most 0 -/
  arg_le : ∀ θ y t, Temp T0 θ → Modest V y → t < V → S.arg θ y t ≤ 0
  /-- (S3) every argument is `(y t - max y) / θ` up to rounding: the error is at most `2 ^ -20` times the sizes of the two scores, divided by `θ`, plus `2 ^ -140` -/
  arg_err : ∀ θ y t w, Temp T0 θ → Modest V y → t < V → w < V → (∀ u, u < V → y u ≤ y w) →
    |S.arg θ y t - (y t - y w) / θ| ≤ (|y t| + |y w|) / (2 ^ 20 * θ) + 1 / 2 ^ 140
  /-- (S4) the exponential of 0 is 1 -/
  exp_zero : S.exp 0 = 1
  /-- (S5) the exponential of a number at most 0 lies between 0 and 1 -/
  exp_unit : ∀ x, x ≤ 0 → 0 ≤ S.exp x ∧ S.exp x ≤ 1
  /-- (S6) underflow: the exponential of a number at most -128 is exactly 0 -/
  exp_under : ∀ x, x ≤ -128 → S.exp x = 0
  /-- (S7) the normalisation keeps an exact 0: if every entry lies between 0 and 1 and some entry is 1, an entry 0 gets the probability 0 -/
  norm_zero : ∀ e, (∀ t, t < V → 0 ≤ e t ∧ e t ≤ 1) → (∃ u, u < V ∧ e u = 1) → ∀ t, t < V → e t = 0 → S.norm e t = 0

/-- **A token that can be taken** from the scores `z`: one with a probability other than 0 at some temperature of the claim, or, in greedy decoding, one with the largest score.
(Restricting the choice to the most likely tokens, as top-k and top-p do, only removes tokens and keeps the most likely one.)

That a token with the probability 0 is never drawn is assumed of the drawing.  It is not strictly true everywhere: PyTorch on an ordinary processor can draw one when its random number is exactly 0, which has a chance of one in
`2 ^ 53` for each of the 478,656 rows of the vocabulary, so about one token in 20 billion drawn. -/
def CanTake (S : Sampler) (V : ℕ) (T0 : ℚ) (z : ℕ → ℚ) (t : ℕ) : Prop :=
  t < V ∧ ((∃ θ, Temp T0 θ ∧ S.probs θ z t ≠ 0) ∨ ∀ u, u < V → z u ≤ z t)

/-- the gap between the scores that the rules need at temperatures up to `T0` -/
def needGap (T0 : ℚ) : ℚ := 128 * T0 + 4

/-- Scores that lie at least `needGap T0` below the score of token `v` get the probability exactly 0, and no token but `v` can be taken. -/
theorem sampler_forces {S : Sampler} {V : ℕ} {T0 : ℚ} (hS : SamplerRules S V T0) {z : ℕ → ℚ} {v : ℕ} (hv : v < V) (hz : Modest V z) {g : ℚ}
    (hd : ∀ t, t < V → t ≠ v → z t + g ≤ z v) (hg : needGap T0 ≤ g) (h0 : 0 ≤ T0) :
    (∀ θ, Temp T0 θ → ∀ t, t < V → t ≠ v → S.probs θ z t = 0) ∧ ∀ t, CanTake S V T0 z t → t = v := by
  unfold needGap at hg
  have top : ∀ u, u < V → z u ≤ z v := by
    intro u hu
    by_cases h : u = v
    · rw [h]
    · have := hd u hu h; linarith
  have part1 : ∀ θ, Temp T0 θ → ∀ t, t < V → t ≠ v → S.probs θ z t = 0 := by
    intro θ hθ t ht hne
    have θ0 : 0 < θ := lt_of_lt_of_le (by norm_num) hθ.1
    have het : S.exp (S.arg θ z t) = 0 := by
      apply hS.exp_under
      have err := (abs_le.mp (hS.arg_err θ z t v hθ hz ht hv top)).2
      have a := hz t ht
      have b := hz v hv
      have dif := hd t ht hne
      obtain ⟨a1, a2⟩ := abs_le.mp a
      obtain ⟨b1, b2⟩ := abs_le.mp b
      norm_num at a a1 a2 b b1 b2
      have T14 : θ ≤ 2 ^ 14 := by have := hθ.2; norm_num; linarith
      have h1 : (z t - z v) / θ ≤ -g / θ := div_le_div_of_nonneg_right (by linarith) θ0.le
      have h2 : (|z t| + |z v|) / (2 ^ 20 * θ) ≤ 2 / θ := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) θ0) θ0]
        have := mul_le_mul_of_nonneg_right (show |z t| + |z v| ≤ 2 * 2 ^ 20 by norm_num; linarith) θ0.le
        linarith
      have h3 : -g / θ + 4 / θ ≤ -128 := by
        rw [← add_div, div_le_iff₀ θ0]
        have := hθ.2
        linarith
      have h4 : (1 : ℚ) / 2 ^ 140 ≤ 2 / θ := by
        rw [div_le_div_iff₀ (by norm_num) θ0]
        norm_num at T14 ⊢; linarith
      have e2 : 2 / θ + 2 / θ = 4 / θ := by ring
      linarith
    refine hS.norm_zero _ (fun u hu => hS.exp_unit _ (hS.arg_le θ z u hθ hz hu)) ⟨v, hv, ?_⟩ t ht het
    rw [hS.arg_top θ z v hθ hz hv top, hS.exp_zero]
  refine ⟨part1, fun t ht => ?_⟩
  by_contra hne
  obtain ⟨htV, ⟨θ, hθ, hp⟩ | hm⟩ := ht
  · exact hp (part1 θ hθ t htV hne)
  · have := hm v hv
    have := hd t htV hne
    linarith

/-- A row that is the next token by a wide margin is the only one that can be taken, at every temperature up to 60. -/
theorem NextF.forced {A : Arith} {txt : ℕ → ℕ} {W : TailQ txt} {y : Col} {r : ℕ} (h : NextF A W y r) (hm : ∀ sc, ScoresF A W y sc → Modest 478656 sc) {S : Sampler}
    (hS : SamplerRules S 478656 60) {sc : ℕ → ℚ} (hs : ScoresF A W y sc) :
    (∀ θ, Temp 60 θ → ∀ r', r' < 478656 → r' ≠ r → S.probs θ sc r' = 0) ∧ ∀ r', CanTake S 478656 60 sc r' → r' = r :=
  sampler_forces hS h.1 (hm sc hs) (h.2 sc hs) (by unfold needGap; norm_num) (by norm_num)

/-- **The token is forced.**  Behind the eleventh layer let the machine columns spell a token `t` that exists.  Then at every temperature up to 60 every other token of the vocabulary
has the probability exactly 0, and no other token can be taken. -/
theorem token_forced (A : Arith) {txt : ℕ → ℕ} (W : TailQ txt) {y : Col} {t : Tok} (ht : Known t) (hy : Spells y t) {S : Sampler} (hS : SamplerRules S 478656 60) {sc : ℕ → ℚ}
    (h : ScoresF A W y sc) :
    (∀ θ, Temp 60 θ → ∀ r, r < 478656 → r ≠ 248320 + tokId t → S.probs θ sc r = 0) ∧ ∀ r, CanTake S 478656 60 sc r → r = 248320 + tokId t :=
  (next_float A W ht hy).1.forced (next_float A W ht hy).2 hS h

/-! ### the rules can be met -/

/-- a sampler that computes without rounding, with a straight line in the place of the exponential -/
def lineSampler (V : ℕ) : Sampler where
  arg θ y t := (y t - if h : (Finset.range V).Nonempty then (Finset.range V).sup' h y else 0) / θ
  exp x := max 0 (1 + x / 128)
  norm e t := e t / ∑ u ∈ Finset.range V, e u

theorem lineSampler_rules (V : ℕ) (T0 : ℚ) : SamplerRules (lineSampler V) V T0 := by
  have top : ∀ (y : ℕ → ℚ) (w : ℕ), w < V → (∀ t, t < V → y t ≤ y w) → (if h : (Finset.range V).Nonempty then (Finset.range V).sup' h y else 0) = y w := by
    intro y w hw hm
    have ne : (Finset.range V).Nonempty := ⟨w, Finset.mem_range.mpr hw⟩
    rw [dite_eq_left ne]
    exact le_antisymm (Finset.sup'_le ne _ fun t ht => hm t (Finset.mem_range.mp ht)) (Finset.le_sup' y (Finset.mem_range.mpr hw))
  have pos : ∀ θ, Temp T0 θ → 0 < θ := fun θ h => lt_of_lt_of_le (by norm_num) h.1
  refine ⟨fun θ y w _ _ hw hm => ?_, fun θ y t hθ _ ht => ?_, fun θ y t w hθ _ _ hw hm => ?_, ?_, fun x hx => ⟨le_max_left _ _, max_le (by norm_num) ?_⟩, fun x hx => ?_, fun e _ _ t _ h0 => ?_⟩
  · show (y w - _) / θ = 0
    rw [top y w hw hm, sub_self, zero_div]
  · have ne : (Finset.range V).Nonempty := ⟨t, Finset.mem_range.mpr ht⟩
    show (y t - _) / θ ≤ 0
    rw [dite_eq_left ne]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Finset.le_sup' y (Finset.mem_range.mpr ht))) (pos θ hθ).le
  · show |(y t - _) / θ - _| ≤ _
    rw [top y w hw hm, sub_self, abs_zero]
    have := pos θ hθ
    positivity
  · show max 0 (1 + (0 : ℚ) / 128) = 1
    norm_num
  · linarith
  · exact max_eq_left (by linarith)
  · show e t / _ = 0
    rw [h0, zero_div]

section
variable (A : Arith)

theorem row_exists (ts : List ℚ) : RowRule A ts (A.rb ts.sum) :=
  ⟨fun _ => rfl, fun _ _ => ⟨ts.sum, rfl, by
    rw [sub_self, abs_zero]; exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (add_nonneg ((abs_nonneg _).trans (abs_sum_le ts)) (div_nonneg (Nat.cast_nonneg _) (by norm_num)))⟩⟩

theorem one_exists (t : ℚ) : RowRule A [t] (A.rb t) := by have := row_exists A [t]; rwa [List.sum_singleton] at this
theorem pair_exists (a b : ℚ) : RowRule A [a, b] (A.rb (a + b)) := by
  have := row_exists A [a, b]; rwa [List.sum_cons, List.sum_singleton] at this

theorem norm_all (N : ℕ) (g x : ℕ → ℚ) : ∃ (n : ℕ → ℚ) (f : ℚ), 0 < f ∧ |f ^ 2 * ((∑ k ∈ Finset.range N, x k ^ 2) / N + 1 / 10 ^ 6) - 1| ≤ 1 / 4096 ∧
    ∀ k, k < N → ∃ y, n k = A.rb y ∧ |y - x k * f * (1 + g k)| ≤ |x k * f * (1 + g k)| / 4096 := by
  have h : 0 < (∑ k ∈ Finset.range N, x k ^ 2) / N + 1 / 10 ^ 6 := by
    have := div_nonneg (Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) => sq_nonneg (x k)) (Nat.cast_nonneg (α := ℚ) N)
    have e : (0 : ℚ) < 1 / 10 ^ 6 := by norm_num
    linarith
  generalize (∑ k ∈ Finset.range N, x k ^ 2) / N + 1 / 10 ^ 6 = m at h
  obtain ⟨f, f0, f1, f2⟩ := exists_rat_pow_btwn (K := ℚ) (n := 2) (by norm_num) (x := (1 - 1 / 4096) / m) (y := (1 + 1 / 4096) / m)
    (div_lt_div_of_pos_right (by norm_num) h) (div_pos (by norm_num) h)
  rw [Rat.cast_id] at f1 f2
  rw [div_lt_iff₀ h] at f1
  rw [lt_div_iff₀ h] at f2
  exact ⟨fun k => A.rb (x k * f * (1 + g k)), f, f0, abs_le.mpr ⟨by linarith, by linarith⟩, fun k _ => ⟨_, rfl, by rw [sub_self, abs_zero]; positivity⟩⟩

theorem norm_existsG (N : ℕ) (g x : ℕ → ℚ) : ∃ n, NormRuleG A N g x n := by
  obtain ⟨n, f, f0, f1, h⟩ := norm_all A N g x
  exact ⟨n, fun _ => ⟨f, f0, f1, fun k hk _ => h k hk⟩⟩

/-- whatever an original layer reads from its state, its results can follow the rules -/
theorem goes_exists (L : LayerQ) (act : ℚ → ℚ) (x m : ℕ → ℚ) : ∃ W y, W.m = m ∧ Goes A L act x W y := by
  obtain ⟨n₁, h1⟩ := norm_existsG A 3968 L.gain1 x
  let z : ℕ → ℚ := fun i => A.rb (prods (L.gate i) n₁).sum
  let p : ℕ → ℚ := fun i => A.rb (m i * act (z i))
  let d : ℕ → ℚ := fun k => A.rb ((List.range 4096).map fun i => L.out k i * p i).sum
  let h : ℕ → ℚ := fun k => A.rb (x k + d k)
  obtain ⟨n₂, h2⟩ := norm_existsG A 3968 L.gain2 h
  let g : ℕ → ℚ := fun i => A.rb (prods (L.ffGate i) n₂).sum
  let u : ℕ → ℚ := fun i => A.rb (prods (L.ffUp i) n₂).sum
  let e : ℕ → ℚ := fun i => A.rb (A.silu16 (g i) * u i)
  let c : ℕ → ℚ := fun k => A.rb ((List.range 9216).map fun i => L.down k i * e i).sum
  exact ⟨⟨n₁, z, m, p, d, h, n₂, g, u, e, c⟩, fun k => A.rb (h k + c k), rfl,
    ⟨h1, fun i _ => row_exists A _, fun i _ => one_exists A _, fun k _ => row_exists A _, fun k _ => pair_exists A _ _, h2, fun i _ => row_exists A _, fun i _ => row_exists A _,
      fun i _ => one_exists A _, fun k _ => row_exists A _, fun k _ => pair_exists A _ _⟩⟩

theorem allGo_exists (Ls : List (LayerQ × Bool)) (x : ℕ → ℚ) : ∃ y, AllGo A Ls x y := by
  induction Ls generalizing x with
  | nil => exact ⟨x, fun _ _ => rfl⟩
  | cons l Ls ih =>
    obtain ⟨L, r⟩ := l
    obtain ⟨W, z, _, hz⟩ := goes_exists A L (if r = true then A.silu else A.sigm) x fun _ => 0
    obtain ⟨y, hy⟩ := ih z
    exact ⟨y, W, z, hz, hy⟩

/-- for every stream behind the machine there are scores that follow the rules -/
theorem scores_exist {txt : ℕ → ℕ} (W : TailQ txt) (y : Col) : ∃ sc, ScoresF A W y sc := by
  obtain ⟨x, hx⟩ := allGo_exists A W.layers (behindQ y)
  obtain ⟨n, hn⟩ := norm_existsG A 3968 W.out.gain x
  exact ⟨fun r => A.rb (prods (W.out.row r) n).sum, x, n, hx, hn, fun r _ => row_exists A _⟩

end

/-- any original layer, with the numbers that the file holds in the machine columns -/
def shutQ (L : LayerQ) : LayerQ where
  gain1 k := if k = 2776 then 0 else L.gain1 k
  gate i k := if k < 2560 then L.gate i k else if k - 2560 = 216 then -65 / 4 else 0
  out := L.out
  gain2 := L.gain2
  ffGate i k := if k < 2560 then L.ffGate i k else 0
  ffUp i k := if k < 2560 then L.ffUp i k else 0
  down := L.down
theorem mutedQ_shutQ (L : LayerQ) : MutedQ (shutQ L) where
  gain := by simp only [shutQ, ite_true]
  gate i _ s _ := by simp only [shutQ]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  ffGate i _ s _ := by simp only [shutQ]; rw [ite_eq_right (by omega)]
  ffUp i _ s _ := by simp only [shutQ]; rw [ite_eq_right (by omega)]

/-- any original last norm and rows, with the numbers that the file holds in the machine columns -/
def headQ (txt : ℕ → ℕ) (O : OutQ) : OutQ where
  gain k := if k < 2560 then O.gain k else (fun s : ℕ => if 194 ≤ s ∧ s < 215 then 2 ^ 20 else if s = 217 then 2 ^ 60 else -1) (k - 2560)
  row r k := if k < 2560 then O.row r k else val16 (vrow txt r (k - 2560))
theorem storedQ_headQ (txt : ℕ → ℕ) (O : OutQ) : StoredQ txt (headQ txt O) where
  gain s _ := by simp only [headQ]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  row r _ s _ := by simp only [headQ]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- any original layers, last norm and rows, with the numbers of the file in the machine columns -/
def tailQ (txt : ℕ → ℕ) (Ls : List (LayerQ × Bool)) (O : OutQ) : TailQ txt where
  layers := Ls.map fun l => (shutQ l.1, l.2)
  muted l hl := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
    exact mutedQ_shutQ _
  out := headQ txt O
  stored := storedQ_headQ txt O
theorem tailQ_exists (txt : ℕ → ℕ) : ∃ W : TailQ txt, W.layers.length = 32 :=
  ⟨tailQ txt ((List.replicate 8 [true, true, true, false]).flatten.map fun b => (⟨0, 0, 0, 0, 0, 0, 0⟩, b)) ⟨0, 0⟩, by simp [tailQ]⟩

end Chip
