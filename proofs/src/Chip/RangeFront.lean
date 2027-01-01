/-
Chip.RangeFront: the values of the token and of the first seven parts, each in its range, at every position of a run.
-/
import Chip.RangeKit

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the values of the token -/

theorem ite_prop {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {x y : α} (h1 : c → P x) (h2 : ¬c → P y) : P (if c then x else y) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

theorem feat_bit (t : Tok) {v : ℕ} (h : v < 132 ∨ (153 ≤ v ∧ v ≠ 155)) : Chip.feat t v = 0 ∨ Chip.feat t v = 1 := by
  unfold Chip.feat
  iterate 16 refine ite_prop (P := fun q : ℚ => q = 0 ∨ q = 1) (fun h => by first | exact Or.inr rfl | exact B_bit _ | (exfalso; omega)) fun h => ?_
  exact Or.inl rfl
theorem feat_codeVal (t : Tok) {v : ℕ} (h1 : 132 ≤ v) (h2 : v < 153) : Chip.feat t v = 128 ∨ Chip.feat t v = -128 := by
  have key : ∀ (p : Prop) [Decidable p], (128 * (2 * B p - 1) : ℚ) = 128 ∨ (128 * (2 * B p - 1) : ℚ) = -128 := fun p _ => by
    rcases B_bit p with h | h <;> rw [h] <;> norm_num
  unfold Chip.feat
  iterate 16 refine ite_prop (P := fun q : ℚ => q = 128 ∨ q = -128) (fun h => by first | exact key _ | (exfalso; omega)) fun h => ?_
  exfalso; omega
theorem feat_tau (t : Tok) : Chip.feat t 155 = -1 := by unfold Chip.feat; simp

namespace Front
variable {σ : Val} (F : Front σ)
include F

theorem one : σ 0 = 1 := by
  obtain ⟨t, h⟩ := F.tok
  rw [h 0 (by norm_num)]; simp [Chip.feat]
theorem tokBit {v : ℕ} (h : v < 132 ∨ (153 ≤ v ∧ v ≠ 155 ∧ v < 286)) : Bit σ v := by
  obtain ⟨t, ht⟩ := F.tok
  unfold Bit; rw [ht v (by omega)]
  exact feat_bit t (h.imp id fun h => ⟨h.1, h.2.1⟩)
theorem code {v : ℕ} (h1 : 132 ≤ v) (h2 : v < 153) : σ v = 128 ∨ σ v = -128 := by
  obtain ⟨t, ht⟩ := F.tok
  rw [ht v (by omega)]; exact feat_codeVal t h1 h2
theorem tau : σ 155 = -1 := by
  obtain ⟨t, ht⟩ := F.tok
  rw [ht 155 (by norm_num)]; exact feat_tau t
theorem text0 : ev σ isText = B False := by
  obtain ⟨t, ht⟩ := F.tok
  unfold isText; rw [ev_dim, ht 153 (by norm_num)]; simp [Chip.feat, B]
theorem tco0 : ev σ isTCO = B False := by
  obtain ⟨t, ht⟩ := F.tok
  unfold isTCO; rw [ev_dim, ht 156 (by norm_num)]; simp [Chip.feat, B]

/-! ### the counters and their marks -/

theorem anchorBits : BitBlock σ 286 16 := by
  obtain ⟨x, _, h⟩ := F.anchor
  exact Block.of_bits h fun _ => rfl

omit F in
theorem halving_of {x reset : Form} {n : ℕ} (h : Counted σ x reset n) (h1 : n ≤ 80) : ev σ x = 0 ∨ ∃ n : ℕ, n ≤ 80 ∧ ev σ x = 1 / 2 ^ n := by
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨n, h1, by rw [h, one_div_pow]⟩
/-- the four counters: 0 or a power of one half -/
theorem counters {v : ℕ} (h : v = 302 ∨ v = 303 ∨ v = 304 ∨ v = 440) : σ v = 0 ∨ ∃ n : ℕ, n ≤ 80 ∧ σ v = 1 / 2 ^ n := by
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨n, h1, h⟩ := F.n; have := halving_of h (by omega); unfold xn at this; simpa only [ev_dim] using this
  · obtain ⟨n, h1, h⟩ := F.j; have := halving_of h (by omega); unfold xj at this; simpa only [ev_dim] using this
  · obtain ⟨n, h1, h⟩ := F.v; have := halving_of h h1; unfold xv at this; simpa only [ev_dim] using this
  · rcases F.cap with h | ⟨k, h1, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, h1, by rw [h, one_div_pow]⟩

theorem cntBits : BitBlock σ 305 63 := by
  obtain ⟨n, _, h⟩ := F.n
  exact fun i hi => Bit.of_B (cnt_val F.one F.e2 h.count i hi)
theorem jtBits : BitBlock σ 368 66 := by
  obtain ⟨n, _, h⟩ := F.j
  exact fun i hi => Bit.of_B (jt_val F.one F.e2 h.count i hi)
theorem vtBits : BitBlock σ 434 3 := by
  obtain ⟨n, _, h⟩ := F.v
  exact fun i hi => Bit.of_B (vt_val F.one F.e2 h.count i hi)
/-- the run mark, the mark of an open tool call, and the mark of a text token that is caught -/
theorem marks : BitBlock σ 437 3 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact Bit.of_bool F.run
  · exact Bit.of_bool F.armed
  · left
    rcases F.armed with h | h
    · refine (capw_val F.one F.e2 (a := False) F.text0 (by rw [h]; simp [B]) F.tco0).trans ?_; simp [B]
    · refine (capw_val F.one F.e2 (a := True) F.text0 (by rw [h]; simp [B]) F.tco0).trans ?_; simp [B]

/-- the marks of the counter of caught text tokens; at an empty row all of them are 1 -/
theorem captBits : BitBlock σ 441 80 := by
  have h0 := F.one
  have t0 : ev σ isTCO = 0 := by rw [F.tco0]; simp [B]
  intro i hi
  rcases F.cap with h | ⟨k, _, h⟩
  · right
    have m : (⟨captId i, thermo xcap isTCO i, 0⟩ : Node) ∈ nodes4 := by
      unfold nodes4; simp only [List.mem_append]
      repeat (first | exact Or.inl ((mem_cat 80).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
    have e := Says.eqns_get F.e4 m
    have x0 : ev σ xcap = 0 := by unfold xcap; rw [ev_dim, h]
    have v : evS σ (thermo xcap isTCO i) = 2 := by
      unfold thermo
      simp only [evS_cons, evS_nil, evU, ev_append, ev_neg σ h0, ev_cst σ h0, ev_smul, t0, x0]
      norm_num
    show σ (captId i) = 1
    rw [e, v]; norm_num
  · exact Bit.of_B (capt_val h0 F.e4 (n := k) (Or.inr ⟨t0, by unfold xcap; rw [ev_dim, h]⟩) i hi)

/-! ### the word index, the digits so far, the place in the record as a number -/

theorem w1Bits : ∃ W, W < 2 ^ 17 ∧ Bits σ (d1 w1Id) 17 W := by
  obtain ⟨x, hx, hX⟩ := F.anchor
  obtain ⟨n, hn, h⟩ := F.n
  have e : ev σ nInt = (n : ℚ) := by rw [nInt_val F.one F.e2 h.count, Nat.min_eq_left hn]
  exact ⟨x + n + 1, by omega, w1_bits F.one hX (by omega) e hn F.e4⟩
theorem wBlock : BitBlock σ 521 33 := by
  obtain ⟨x, hx, hX⟩ := F.anchor
  obtain ⟨n, hn, h⟩ := F.n
  have e : ev σ nInt = (n : ℚ) := by rw [nInt_val F.one F.e2 h.count, Nat.min_eq_left hn]
  have a := Block.of_bits (a := 521) (w_bits F.one hX (by omega) e hn F.e4) fun _ => rfl
  have b := Block.of_bits (a := 537) (w1_bits F.one hX (by omega) e hn F.e4) fun _ => rfl
  intro i hi
  by_cases h16 : i < 16
  · exact a i h16
  · have := b (i - 16) (by omega); rwa [show 537 + (i - 16) = 521 + i by omega] at this
theorem ndBits : BitBlock σ 554 8 := by
  obtain ⟨j, _, hj⟩ := F.j
  obtain ⟨v, _, hv⟩ := F.v
  intro i hi
  have := nd_val F.one F.e4 (jInt_val F.one F.e2 hj.count) (Nat.min_le_right j 66) (vInt_val F.one F.e2 hv.count) (Nat.min_le_right v 3) (i + 1) (by omega) (by omega)
  have e : ndId (i + 1) = 554 + i := by unfold ndId; omega
  rw [e] at this; exact Bit.of_B this
/-- the place in the record has seven bits; two of them are never set, because no record is longer than twelve tokens, and the place far behind a start token is 66 -/
theorem jbinBlock : Block σ 889 7 fun i => if i = 4 ∨ i = 5 then 0 else 1 := by
  obtain ⟨j, j1, hj⟩ := F.j
  have hB := jbin_bits F.one F.e4 (jInt_val F.one F.e2 hj.count) (Nat.min_le_right j 66)
  have b := Block.of_bits (a := 889) hB fun _ => rfl
  intro i hi
  beta_reduce
  split_ifs with h
  · have := hB i hi
    have off : (min j 66).testBit i = false := by
      rcases j1 with j1 | rfl
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show min j 66 < 2 ^ 4 by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      · rcases h with rfl | rfl <;> decide
    rw [show d1 jbinId i = dim (889 + i) from rfl, ev_dim, off] at this
    exact ⟨0, le_rfl, by rw [this]; simp [B]⟩
  · exact (b i hi).up

end Front

end Chip
