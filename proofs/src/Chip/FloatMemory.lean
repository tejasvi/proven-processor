/-
Chip.FloatMemory: what the original layers remember.  24 of the 32 original layers are recurrent: each keeps states of 32 tables with 128 rows and 128 columns, which every token may fade and change.  At
a token of the machine they stay as they are, number by number: the decay is 1 and the write gate is 0.  So at the end of a run these layers remember the text in front of the start token, and nothing
else.

The facts about the published file that are used, compared with the eight weight files number by number: in each of the 24 recurrent original layers the 32 rows of `in_proj_a.weight` and the 32 rows of
`in_proj_b.weight` hold -16.25 in column 2776 and 0 in the other 1,407 machine columns, and the 32 numbers of `dt_bias` lie between -7.47 and 19.125.  (`MutedMem`)
-/
import Chip.FloatSay

open scoped BigOperators

namespace Chip

open M (Tok)

/-! ### the recurrent step of an original layer -/

/-- The single operations of the recurrent step in 32 bits, as far as they matter here.  `Is32`: the 32-bit numbers; `r`: rounding to 32 bits; `soft`: the softplus function `log (1 + exp y)`, which is 0
in 32 bits for every number up to -128; `ex`: the exponential function. -/
structure Arith32 where
  Is32 : ℚ → Prop
  r : ℚ → ℚ
  r_id : ∀ y, Is32 y → r y = y
  r_mono : ∀ y y', y ≤ y' → r y ≤ r y'
  zero : Is32 0
  low : Is32 (-128)
  soft : ℚ → ℚ
  soft_zero : ∀ y, y ≤ -128 → soft y = 0
  ex : ℚ → ℚ
  ex_zero : ex 0 = 1

/-- The stored numbers of a recurrent original layer that decide what happens to its states, for its 32 heads: the rows of the decay (`in_proj_a.weight`), a number that is added to them (`dt_bias`) and a
factor (`exp A_log`), and the rows of the write gate (`in_proj_b.weight`). -/
structure MemQ where
  a : ℕ → ℕ → ℚ
  bias : ℕ → ℚ
  rate : ℕ → ℚ
  b : ℕ → ℕ → ℚ

/-- the stored numbers in the machine columns -/
structure MutedMem (M : MemQ) : Prop where
  a : ∀ h, h < 32 → ∀ s, s < 1408 → M.a h (2560 + s) = if s = 216 then -65 / 4 else 0
  b : ∀ h, h < 32 → ∀ s, s < 1408 → M.b h (2560 + s) = if s = 216 then -65 / 4 else 0
  bias : ∀ h, h < 32 → M.bias h ≤ 20

/-- **The recurrent step of head `h` of an original layer at one token**, as the published code computes it.  `n`: the normed stream; `S`, `S'`: the state before and behind; `k`, `v`: key and value,
any numbers.  The state is multiplied by the decay `ex (-rate * softplus (a + bias))`; then the row number times a correction is added: the value minus what the key reads (`m`, any number), times
the write gate `sigmoid b`.  (That `k`, `v` and `m` are numbers, none of them infinite or undefined, is an assumption.) -/
def MemStep (A : Arith) (B : Arith32) (M : MemQ) (n : ℕ → ℚ) (h : ℕ) (S S' : St) : Prop :=
  ∃ (a b : ℚ) (k v m : ℕ → ℚ), RowRule A (prods (M.a h) n) a ∧ RowRule A (prods (M.b h) n) b ∧
    ∀ r c, r < 128 → c < 128 → S' r c = B.r (B.r (S r c * B.ex (B.r (-M.rate h * B.soft (B.r (a + M.bias h))))) + B.r (k r * B.r (B.r (v c - m c) * A.sigm b)))

/-- One token passes the original layers, with their states.  `S i h`, `S' i h`: the state of head `h` of the `i`-th layer before and behind (used for the recurrent layers, which are marked `true`). -/
def AllKeep (A : Arith) (B : Arith32) (Ms : ℕ → MemQ) (S S' : ℕ → ℕ → St) : ℕ → List (LayerQ × Bool) → (ℕ → ℚ) → Prop
  | _, [], _ => True
  | i, (L, r) :: Ls, x => ∃ W z, Goes A L (if r = true then A.silu else A.sigm) x W z ∧ (r = true → ∀ h, h < 32 → MemStep A B (Ms i) W.n₁ h (S i h) (S' i h)) ∧
      AllKeep A B Ms S S' (i + 1) Ls z

/-! ### at a token of the machine -/

section
variable {A : Arith} {B : Arith32} {y : Col} {t : Tok} (hy : Spells y t) {x : ℕ → ℚ} (hx : ∀ k, k < 3968 → x k = behindQ y k)
include hy hx

/-- a row that holds -16.25 in column 2776 and nothing in the other machine columns gives a number below -512 -/
theorem low_row {g n w : ℕ → ℚ} (hn : NormRuleG A 3968 g x n) (hg : g 2776 = 0) (hw : ∀ s, s < 1408 → w (2560 + s) = if s = 216 then -65 / 4 else 0) {z : ℚ}
    (h : RowRule A (prods w n) z) : z ≤ -512 := by
  obtain ⟨n0, n6, _⟩ := normed hy hx hn
  obtain ⟨a1, a2⟩ := n6 hg
  have term : ∀ k, k < 3968 → k ≠ 2776 → w k * n k = 0 := by
    intro k hk hne
    by_cases ho : k < 2560
    · rw [n0 k hk (Or.inl (col_o hx k ho)), mul_zero]
    · have := hw (k - 2560) (by omega)
      rw [show 2560 + (k - 2560) = k by omega, ite_eq_right (by omega)] at this
      rw [this, zero_mul]
  have g6 : w 2776 = -65 / 4 := by have := hw 216 (by norm_num); rwa [ite_eq_left rfl] at this
  have mem : 2776 ∈ Finset.range 3968 := Finset.mem_range.mpr (by norm_num)
  have sizes : ∑ k ∈ Finset.range 3968, |w k * n k| = -(-65 / 4 * n 2776) := by
    rw [Finset.sum_eq_single 2776 (fun k hk hne => by rw [term k (Finset.mem_range.mp hk) hne, abs_zero]) fun hn => absurd mem hn, g6, abs_of_neg (show -65 / 4 * n 2776 < 0 by linarith)]
  obtain ⟨s, hs, hc⟩ := h.close (by rw [sizes]; norm_num; linarith)
  rw [sizes, Finset.sum_eq_single 2776 (fun k hk hne => term k (Finset.mem_range.mp hk) hne) fun hn => absurd mem hn, g6] at hc
  have s1 : s ≤ -512 := by have := (abs_le.mp hc).2; linarith
  rw [hs]
  have := A.rb_mono _ _ s1
  rwa [A.rb_short (-512) ⟨-1, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩] at this

/-- **At a token of the machine a head of a recurrent original layer keeps its state**, number by number: its decay is 1 and its write gate is 0. -/
theorem MemStep.same {M : MemQ} (hM : MutedMem M) {g n : ℕ → ℚ} (hn : NormRuleG A 3968 g x n) (hg : g 2776 = 0) {h : ℕ} (hh : h < 32) {S S' : St} (R : MemStep A B M n h S S')
    (hS : ∀ r c, r < 128 → c < 128 → B.Is32 (S r c)) : ∀ r c, r < 128 → c < 128 → S' r c = S r c := by
  obtain ⟨a, b, k, v, m, ha, hb, step⟩ := R
  have la := low_row hy hx hn hg (hM.a h hh) ha
  have lb := low_row hy hx hn hg (hM.b h hh) hb
  have r0 : B.r 0 = 0 := B.r_id 0 B.zero
  have soft : B.soft (B.r (a + M.bias h)) = 0 := by
    apply B.soft_zero
    have : a + M.bias h ≤ -128 := by have := hM.bias h hh; linarith
    have := B.r_mono _ _ this
    rwa [B.r_id _ B.low] at this
  intro r c hr hc
  rw [step r c hr hc, soft, mul_zero, r0, B.ex_zero, mul_one, A.sigm_zero b (by linarith), mul_zero, r0, mul_zero, r0, add_zero, B.r_id _ (hS r c hr hc), B.r_id _ (hS r c hr hc)]

end

/-- **At a token of the machine all recurrent original layers keep their states.** -/
theorem AllKeep.same {A : Arith} {B : Arith32} {Ms : ℕ → MemQ} {S S' : ℕ → ℕ → St} {y : Col} {t : Tok} (hy : Spells y t) (Ls : List (LayerQ × Bool)) (hL : ∀ l ∈ Ls, MutedQ l.1) {i : ℕ}
    (hM : ∀ j, Ls[j]?.map (·.2) = some true → MutedMem (Ms (i + j))) (hS : ∀ j h r c, h < 32 → r < 128 → c < 128 → B.Is32 (S (i + j) h r c)) {x : ℕ → ℚ}
    (hx : ∀ k, k < 3968 → x k = behindQ y k) (G : AllKeep A B Ms S S' i Ls x) :
    ∀ j, Ls[j]?.map (·.2) = some true → ∀ h r c, h < 32 → r < 128 → c < 128 → S' (i + j) h r c = S (i + j) h r c := by
  induction Ls generalizing x i with
  | nil => intro j hj; simp at hj
  | cons l Ls ih =>
    obtain ⟨L, rec⟩ := l
    obtain ⟨W, z, h1, h2, h3⟩ := G
    have ha : ∀ z, z ≤ -128 → (if rec = true then A.silu else A.sigm) z = 0 := by
      intro z hz
      cases rec
      · exact A.sigm_zero z hz
      · exact A.silu_zero z (Or.inl hz)
    have hz := h1.same hy hx (hL _ List.mem_cons_self) ha
    have next := ih (i := i + 1) (fun l hl => hL l (List.mem_cons_of_mem _ hl)) (fun j hj => by rw [show i + 1 + j = i + (j + 1) by omega]; exact hM (j + 1) (by simpa using hj))
      (fun j h r c a b d => by rw [show i + 1 + j = i + (j + 1) by omega]; exact hS (j + 1) h r c a b d) hz h3
    intro j hj h r c hh hr hc
    cases j with
    | zero =>
      have hrec : rec = true := by simpa using hj
      exact (h2 hrec h hh).same hy hx (hM 0 hj) h1.norm1 (hL _ List.mem_cons_self).gain hh (fun r c hr hc => hS 0 h r c hh hr hc) r c hr hc
    | succ j =>
      have := next j (by simpa using hj) h r c hh hr hc
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

/-! ### along a run -/

/-- The original layers with their states along a run.  `y n`: the machine columns behind the machine's last layer at position `n`; `H i h n`: the state of head `h` of the `i`-th original layer after
position `n`, in 32-bit numbers at the start.  At every position from 3 on one token passes the layers. -/
structure Remembers (A : Arith) (B : Arith32) {txt : ℕ → ℕ} (W : TailQ txt) (Ms : ℕ → MemQ) (N : ℕ) (y : ℕ → Col) (H : ℕ → ℕ → ℕ → St) : Prop where
  muted : ∀ i, W.layers[i]?.map (·.2) = some true → MutedMem (Ms i)
  start : ∀ i h r c, h < 32 → r < 128 → c < 128 → B.Is32 (H i h 2 r c)
  rest : ∀ i, W.layers[i]?.map (·.2) ≠ some true → ∀ h n, H i h n = H i h 2
  step : ∀ n, 3 ≤ n → n ≤ N → AllKeep A B Ms (fun i h => H i h (n - 1)) (fun i h => H i h n) 0 W.layers (behindQ (y n))

/-- **Along the records of a run the original recurrent layers keep their states**: what they hold at any position, and so whatever they read there, comes from the text in front of the start
token alone. -/
theorem Remembers.kept {A : Arith} {B : Arith32} {txt : ℕ → ℕ} {W : TailQ txt} {Ms : ℕ → MemQ} {N : ℕ} {y : ℕ → Col} {H : ℕ → ℕ → ℕ → St} (R : Remembers A B W Ms N y H) {q : ℕ} (hq : q ≤ N + 1)
    (hsp : ∀ n, 3 ≤ n → n < q → ∃ t, Spells (y n) t) : ∀ n, 2 ≤ n → n < q → ∀ i h r c, h < 32 → r < 128 → c < 128 → H i h n r c = H i h 2 r c := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _ i h r c _ _ _; rfl
  | succ n hn ih =>
    intro hlt i h r c hh hr hc
    have old := ih (by omega)
    by_cases hi : W.layers[i]?.map (·.2) = some true
    · obtain ⟨t, ht⟩ := hsp (n + 1) (by omega) hlt
      have st := R.step (n + 1) (by omega) (by omega)
      rw [show n + 1 - 1 = n from rfl] at st
      have := AllKeep.same ht W.layers W.muted (i := 0) (fun j hj => by rw [Nat.zero_add]; exact R.muted j hj)
        (fun j h r c a b d => by show B.Is32 (H (0 + j) h n r c); rw [old (0 + j) h r c a b d]; exact R.start _ _ _ _ a b d) (fun _ _ => rfl) st i hi h r c hh hr hc
      rw [Nat.zero_add] at this
      exact this.trans (old i h r c hh hr hc)
    · rw [R.rest i hi h (n + 1)]

end Chip
