/-
Chip.Spell: the word that the last tokens of a record spell, as the register file and the data memory take it.
-/
import Chip.HeadsRam

open scoped BigOperators

namespace Chip

open M (Tok Word)

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n)
include T hn

/-- the payload bits of a value piece, by family -/
theorem Trace.payV (i : ℕ) (hi : i < 15) : ev (σ n) (pV i) = B ((tok n).fam = 0 ∧ (tok n).pay.testBit i = true) := by
  unfold pV; rw [ev_dim, T.feat n hn (21 + i) ⟨by omega, by omega, by omega⟩]
  unfold Chip.feat
  simp only [show ¬(21 + i = 0) by omega, show ¬(21 + i ≤ 20) by omega, show 21 + i < 36 by omega, ite_true, ite_false, show 21 + i - 21 = i by omega]
  rfl
theorem Trace.payF0 (i : ℕ) (hi : i < 15) : ev (σ n) (pF0 i) = B ((tok n).fam = 1 ∧ (tok n).pay.testBit i = true) := by
  unfold pF0; rw [ev_dim, T.feat n hn (36 + i) ⟨by omega, by omega, by omega⟩]
  unfold Chip.feat
  simp only [show ¬(36 + i = 0) by omega, show ¬(36 + i ≤ 20) by omega, show ¬(36 + i < 36) by omega, show 36 + i < 51 by omega, ite_true, ite_false,
    show 36 + i - 36 = i by omega]
  rfl
theorem Trace.payF1 (i : ℕ) (hi : i < 15) : ev (σ n) (pF1 i) = B ((tok n).fam = 2 ∧ (tok n).pay.testBit i = true) := by
  unfold pF1; rw [ev_dim, T.feat n hn (51 + i) ⟨by omega, by omega, by omega⟩]
  unfold Chip.feat
  simp only [show ¬(51 + i = 0) by omega, show ¬(51 + i ≤ 20) by omega, show ¬(51 + i < 36) by omega, show ¬(51 + i < 51) by omega, show 51 + i < 66 by omega,
    ite_true, ite_false, show 51 + i - 51 = i by omega]
  rfl
theorem Trace.payF2 (i : ℕ) (hi : i < 2) : ev (σ n) (pF2 i) = B ((tok n).fam = 3 ∧ (tok n).pay.testBit i = true) := by
  unfold pF2; rw [ev_dim, T.feat n hn (66 + i) ⟨by omega, by omega, by omega⟩]
  unfold Chip.feat
  simp only [show ¬(66 + i = 0) by omega, show ¬(66 + i ≤ 20) by omega, show ¬(66 + i < 36) by omega, show ¬(66 + i < 51) by omega, show ¬(66 + i < 66) by omega,
    show 66 + i < 68 by omega, ite_true, ite_false, show 66 + i - 66 = i by omega]
  rfl

theorem Trace.fV : ev (σ n) isV = B ((tok n).fam = 0) := T.fam hn 0 (by norm_num)
theorem Trace.fF1 : ev (σ n) isF1 = B ((tok n).fam = 2) := T.fam hn 2 (by norm_num)
theorem Trace.fF2 : ev (σ n) isF2 = B ((tok n).fam = 3) := T.fam hn 3 (by norm_num)
theorem Trace.fSS : ev (σ n) (isSS0 ++ isSS1) = B ((tok n).fam = 15 ∨ (tok n).fam = 16) := by
  rw [T.fams hn [15, 16] (by decide) (by decide) (isSS0 ++ isSS1) rfl]; exact B_congr (by simp)

end

/-- the difference form of a value piece at any position is not negative -/
theorem piece_nonneg {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) (n i : ℕ) (hi : i < 15) :
    0 ≤ ev (σ n) (pieceF isF1 i) ∧ 0 ≤ ev (σ n) (pieceF isF2 i) ∧ 0 ≤ ev (σ n) (pieceF (isSS0 ++ isSS1) i) := by
  unfold pieceF
  simp only [ev_append, ev_smul]
  by_cases hn : 3 ≤ n
  · have a := T.payV hn i hi
    have b := T.fV hn
    have c : ev (σ n) (pV i) ≤ ev (σ n) isV := by
      rw [a, b]; by_cases h : (tok n).fam = 0
      · rw [B_true h]; exact B_le_one _
      · rw [B_false h, B_false (fun x => h x.1)]
    have d1 : 0 ≤ ev (σ n) isF1 := by rw [T.fF1 hn]; exact B_nonneg _
    have d2 : 0 ≤ ev (σ n) isF2 := by rw [T.fF2 hn]; exact B_nonneg _
    have d3 : 0 ≤ ev (σ n) isSS0 := by have := T.fam hn 15 (by norm_num); rw [show isSS0 = dim (15 + 1) from rfl, this]; exact B_nonneg _
    have d4 : 0 ≤ ev (σ n) isSS1 := by have := T.fam hn 16 (by norm_num); rw [show isSS1 = dim (16 + 1) from rfl, this]; exact B_nonneg _
    push_cast; refine ⟨by linarith, by linarith, by linarith⟩
  · have h := T.start n (by omega)
    have c := h.piece i hi
    obtain ⟨k0, k1, k2, k3, k4⟩ := h.kinds
    push_cast; refine ⟨by linarith, by linarith, by linarith⟩

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n)
include T hn

omit T hn in
/-- a difference channel whose present part is 0 stays closed -/
theorem closed {last : Form} {i k : ℕ} (h0 : ev (σ n) (pieceF last i) = 0) (h1 : 0 ≤ ev (σ (n - k)) (pieceF last i)) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    max (chv σ n ⟨0, smul 128 (pieceF last i), if k = 1 then [1, -1, 0, 0] else if k = 2 then [1, 0, -1, 0] else [1, 0, 0, -1]⟩) 0 = 0 := by
  apply max_eq_right
  unfold chv
  rcases hk with rfl | rfl | rfl <;> simp only [tapAt, ev_smul] <;> norm_num [h0] <;> linarith

omit T hn in
/-- a difference channel whose present part is 1 gives the bit of the piece `k` positions back -/
theorem opened {last : Form} {i k : ℕ} {p : ℕ} (h0 : ev (σ n) (pieceF last i) = 1) (h1 : ev (σ (n - k)) (pieceF last i) = 1 - B (p.testBit i = true))
    (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    max (chv σ n ⟨0, smul 128 (pieceF last i), if k = 1 then [1, -1, 0, 0] else if k = 2 then [1, 0, -1, 0] else [1, 0, 0, -1]⟩) 0 = 128 * B (p.testBit i = true) := by
  have hb := B_nonneg (p.testBit i = true)
  have e : chv σ n ⟨0, smul 128 (pieceF last i), if k = 1 then [1, -1, 0, 0] else if k = 2 then [1, 0, -1, 0] else [1, 0, 0, -1]⟩ = 128 * B (p.testBit i = true) := by
    unfold chv
    rcases hk with rfl | rfl | rfl <;> simp only [tapAt, ev_smul] <;> norm_num [h0, h1] <;> ring
  rw [e, max_eq_left (by linarith)]

/-- the form of a piece at a value token -/
theorem piece_at_V {last : Form} {i : ℕ} (hi : i < 15) (hf : (tok n).fam = 0) (hl : ev (σ n) last = 0) :
    ev (σ n) (pieceF last i) = 1 - B ((tok n).pay.testBit i = true) := by
  unfold pieceF
  rw [ev_append, ev_append, ev_smul, T.payV hn i hi, T.fV hn, hl, B_true hf]
  rw [show B ((tok n).fam = 0 ∧ (tok n).pay.testBit i = true) = B ((tok n).pay.testBit i = true) from B_congr ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩]
  push_cast; ring

/-- the form of a piece at another token -/
theorem piece_else {last : Form} {i : ℕ} (hi : i < 15) (hf : (tok n).fam ≠ 0) : ev (σ n) (pieceF last i) = ev (σ n) last := by
  unfold pieceF
  rw [ev_append, ev_append, ev_smul, T.payV hn i hi, T.fV hn, B_false hf, B_false (fun h => hf h.1)]; push_cast; ring

/-- the marks "last piece" at a value token are 0 -/
theorem marks_at_V (hf : (tok n).fam = 0) : ev (σ n) isF1 = 0 ∧ ev (σ n) isF2 = 0 ∧ ev (σ n) (isSS0 ++ isSS1) = 0 := by
  rw [T.fF1 hn, T.fF2 hn, T.fSS hn, B_false (by omega), B_false (by omega), B_false (by omega)]; exact ⟨rfl, rfl, rfl⟩

end

theorem blt_no {m n : ℕ} (h : ¬m < n) : Nat.blt m n = false := by
  cases hb : Nat.blt m n
  · rfl
  · exact absurd (by simpa [Nat.blt_eq] using hb) h
theorem blt_true' {m n : ℕ} (h : Nat.blt m n = true) : m < n := by simpa [Nat.blt_eq] using h

/-- the number that a finished value record spells: one piece sign-extended, two pieces sign-extended, or three pieces -/
def spelled (t2 t1 t0 : Tok) : ℕ → Bool := fun i =>
  if t0.fam = 1 then t0.pay.testBit (min i 14)
  else if t0.fam = 2 then (if i < 15 then t1.pay.testBit i else t0.pay.testBit (min (i - 15) 14))
  else if i < 15 then t2.pay.testBit i else if i < 30 then t1.pay.testBit (i - 15) else t0.pay.testBit (i - 30)

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n)
include T hn

omit T hn in
theorem pos_or_zero (p : Prop) [Decidable p] : max (128 * B p) 0 = 128 * B p := max_eq_left (by have := B_nonneg p; linarith)

/-- The sources of register bit `i` at the last token of a value: they add up to the bit that the record spells, if no link stands one position before. -/
theorem spell_reg (h : (tok n).fam = 1 ∨ ((tok n).fam = 2 ∧ (tok (n - 1)).fam = 0 ∧ 3 ≤ n - 1) ∨
      ((tok n).fam = 3 ∧ (tok (n - 1)).fam = 0 ∧ (tok (n - 2)).fam = 0 ∧ 3 ≤ n - 2))
    (hl : ∀ i, 2 ≤ i → i < 20 → ev (σ (n - 1)) (dim (linkId i)) = 0) (i : ℕ) (hi : i < 32) :
    ((regSrc i).map fun s => max (chv σ n ⟨0, smul 128 s.1, s.2⟩) 0).sum = 128 * B (spelled (tok (n - 2)) (tok (n - 1)) (tok n) i = true) := by
  have nV : (tok n).fam ≠ 0 := by omega
  -- the link source
  have link : ((bif (Nat.ble 2 i && Nat.blt i 20) then [(dim (linkId i), ([0, 1, 0, 0] : List ℤ))] else []).map
      fun s : Form × List ℤ => max (chv σ n ⟨0, smul 128 s.1, s.2⟩) 0).sum = 0 := by
    cases hb : (Nat.ble 2 i && Nat.blt i 20)
    · rfl
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hb
      have := hl i hb.1 (blt_true' hb.2)
      simp [chv_last, ev_smul, this]
  -- plain sources and difference sources
  have plain : ∀ f : Form, chv σ n ⟨0, smul 128 f, [1, 0, 0, 0]⟩ = 128 * ev (σ n) f := by intro f; rw [chv_now, ev_smul]; norm_num
  have p1 : ∀ k, k < 15 → max (chv σ n ⟨0, smul 128 (pieceF isF1 k), [1, -1, 0, 0]⟩) 0 =
      if (tok n).fam = 2 then 128 * B ((tok (n - 1)).pay.testBit k = true) else 0 := by
    intro k hk
    by_cases h2 : (tok n).fam = 2
    · rw [ite_eq_left h2]
      obtain ⟨a, b⟩ : (tok (n - 1)).fam = 0 ∧ 3 ≤ n - 1 := by omega
      exact opened (k := 1) (by rw [piece_else T hn hk nV, T.fF1 hn, B_true h2]) (piece_at_V T b hk a (marks_at_V T b a).1) (Or.inl rfl)
    · rw [ite_eq_right h2]
      exact closed (k := 1) (by rw [piece_else T hn hk nV, T.fF1 hn, B_false h2]) (piece_nonneg T _ k hk).1 (Or.inl rfl)
  have p2 : ∀ k, k < 15 → max (chv σ n ⟨0, smul 128 (pieceF isF2 k), [1, 0, -1, 0]⟩) 0 =
      if (tok n).fam = 3 then 128 * B ((tok (n - 2)).pay.testBit k = true) else 0 := by
    intro k hk
    by_cases h3 : (tok n).fam = 3
    · rw [ite_eq_left h3]
      obtain ⟨a, b⟩ : (tok (n - 2)).fam = 0 ∧ 3 ≤ n - 2 := by omega
      exact opened (k := 2) (by rw [piece_else T hn hk nV, T.fF2 hn, B_true h3]) (piece_at_V T b hk a (marks_at_V T b a).2.1) (Or.inr (Or.inl rfl))
    · rw [ite_eq_right h3]
      exact closed (k := 2) (by rw [piece_else T hn hk nV, T.fF2 hn, B_false h3]) (piece_nonneg T _ k hk).2.1 (Or.inr (Or.inl rfl))
  have p3 : ∀ k, k < 15 → max (chv σ n ⟨0, smul 128 (pieceF isF2 k), [1, -1, 0, 0]⟩) 0 =
      if (tok n).fam = 3 then 128 * B ((tok (n - 1)).pay.testBit k = true) else 0 := by
    intro k hk
    by_cases h3 : (tok n).fam = 3
    · rw [ite_eq_left h3]
      obtain ⟨a, b⟩ : (tok (n - 1)).fam = 0 ∧ 3 ≤ n - 1 := by omega
      exact opened (k := 1) (by rw [piece_else T hn hk nV, T.fF2 hn, B_true h3]) (piece_at_V T b hk a (marks_at_V T b a).2.1) (Or.inl rfl)
    · rw [ite_eq_right h3]
      exact closed (k := 1) (by rw [piece_else T hn hk nV, T.fF2 hn, B_false h3]) (piece_nonneg T _ k hk).2.1 (Or.inl rfl)
  unfold regSrc
  rw [List.map_append, List.sum_append, link, add_zero]
  by_cases h15 : i < 15
  · rw [show Nat.blt i 15 = true by simpa [Nat.blt_eq] using h15, Bool.cond_true]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, plain, p1 i h15, p2 i h15, T.payF0 hn i h15, pos_or_zero]
    unfold spelled
    rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
    · simp [h, show min i 14 = i by omega]
    · simp [h, h15, B]
    · simp [h, h15, B]
  · rw [blt_no h15, Bool.cond_false]
    by_cases h30 : i < 30
    · rw [show Nat.blt i 30 = true by simpa [Nat.blt_eq] using h30, Bool.cond_true]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, plain, p3 (i - 15) (by omega), ev_append, T.payF1 hn (i - 15) (by omega),
        T.payF0 hn 14 (by omega)]
      unfold spelled
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
      · simp [h, show min i 14 = 14 by omega, B]; split_ifs <;> norm_num
      · simp [h, h15, show min (i - 15) 14 = i - 15 by omega, B]; split_ifs <;> norm_num
      · simp [h, h15, h30, B]
    · rw [blt_no h30, Bool.cond_false]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, plain, ev_append, T.payF2 hn (i - 30) (by omega), T.payF1 hn 14 (by omega),
        T.payF0 hn 14 (by omega)]
      unfold spelled
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
      · simp [h, show min i 14 = 14 by omega, B]; split_ifs <;> norm_num
      · simp [h, h15, show min (i - 15) 14 = 14 by omega, B]; split_ifs <;> norm_num
      · simp [h, h15, h30, B]; split_ifs <;> norm_num

/-- the sources of register bit `i` at a jump: the link bits one position before -/
theorem spell_link (h : (tok n).fam = 4) {W : ℕ} (hl : ∀ i, 2 ≤ i → i < 20 → ev (σ (n - 1)) (dim (linkId i)) = B (W.testBit i = true))
    (hW : W < 2 ^ 20) (hW4 : W % 4 = 0) (i : ℕ) (hi : i < 32) :
    ((regSrc i).map fun s => max (chv σ n ⟨0, smul 128 s.1, s.2⟩) 0).sum = 128 * B (W.testBit i = true) := by
  have nV : (tok n).fam ≠ 0 := by omega
  have plain : ∀ f : Form, chv σ n ⟨0, smul 128 f, [1, 0, 0, 0]⟩ = 128 * ev (σ n) f := by intro f; rw [chv_now, ev_smul]; norm_num
  have p1 : ∀ k, k < 15 → max (chv σ n ⟨0, smul 128 (pieceF isF1 k), [1, -1, 0, 0]⟩) 0 = 0 := fun k hk =>
    closed (k := 1) (by rw [piece_else T hn hk nV, T.fF1 hn, B_false (by omega)]) (piece_nonneg T _ k hk).1 (Or.inl rfl)
  have p2 : ∀ k, k < 15 → max (chv σ n ⟨0, smul 128 (pieceF isF2 k), [1, 0, -1, 0]⟩) 0 = 0 := fun k hk =>
    closed (k := 2) (by rw [piece_else T hn hk nV, T.fF2 hn, B_false (by omega)]) (piece_nonneg T _ k hk).2.1 (Or.inr (Or.inl rfl))
  have p3 : ∀ k, k < 15 → max (chv σ n ⟨0, smul 128 (pieceF isF2 k), [1, -1, 0, 0]⟩) 0 = 0 := fun k hk =>
    closed (k := 1) (by rw [piece_else T hn hk nV, T.fF2 hn, B_false (by omega)]) (piece_nonneg T _ k hk).2.1 (Or.inl rfl)
  have link : ((bif (Nat.ble 2 i && Nat.blt i 20) then [(dim (linkId i), ([0, 1, 0, 0] : List ℤ))] else []).map
      fun s : Form × List ℤ => max (chv σ n ⟨0, smul 128 s.1, s.2⟩) 0).sum = 128 * B (W.testBit i = true) := by
    cases hb : (Nat.ble 2 i && Nat.blt i 20)
    · have : W.testBit i = false := by
        have hc : ¬(2 ≤ i ∧ i < 20) := by
          rintro ⟨a, b⟩
          have : (Nat.ble 2 i && Nat.blt i 20) = true := by simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨a, by simpa [Nat.blt_eq] using b⟩
          rw [this] at hb; simp at hb
        by_cases h2 : i < 2
        · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
          interval_cases i <;> omega
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [this]; simp [B]
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hb
      have := hl i hb.1 (blt_true' hb.2)
      simp only [Bool.cond_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, chv_last, ev_smul, this]
      rw [show ((128 : ℤ) : ℚ) = 128 by norm_num, pos_or_zero]
  unfold regSrc
  rw [List.map_append, List.sum_append, link]
  have z : ((bif Nat.blt i 15 then [(pF0 i, ([1, 0, 0, 0] : List ℤ)), (pieceF isF1 i, [1, -1, 0, 0]), (pieceF isF2 i, [1, 0, -1, 0])]
      else bif Nat.blt i 30 then [(pF1 (i - 15) ++ pF0 14, [1, 0, 0, 0]), (pieceF isF2 (i - 15), [1, -1, 0, 0])]
      else [(pF2 (i - 30) ++ pF1 14 ++ pF0 14, [1, 0, 0, 0])]).map fun s => max (chv σ n ⟨0, smul 128 s.1, s.2⟩) 0).sum = 0 := by
    by_cases h15 : i < 15
    · rw [show Nat.blt i 15 = true by simpa [Nat.blt_eq] using h15, Bool.cond_true]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, plain, p1 i h15, p2 i h15, T.payF0 hn i h15]
      simp [h, B]
    · rw [blt_no h15, Bool.cond_false]
      by_cases h30 : i < 30
      · rw [show Nat.blt i 30 = true by simpa [Nat.blt_eq] using h30, Bool.cond_true]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, plain, p3 (i - 15) (by omega), ev_append, T.payF1 hn (i - 15) (by omega),
          T.payF0 hn 14 (by omega)]
        simp [h, B]
      · rw [blt_no h30, Bool.cond_false]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, plain, ev_append, T.payF2 hn (i - 30) (by omega), T.payF1 hn 14 (by omega),
          T.payF0 hn 14 (by omega)]
        simp [h, B]
  rw [z, zero_add]

/-- the second block of a memory row at a store of a merged word: the word that the three value tokens before spell -/
theorem spell_ram (h : (tok n).fam = 15 ∨ (tok n).fam = 16) (h1 : (tok (n - 1)).fam = 0) (h2 : (tok (n - 2)).fam = 0) (h3 : (tok (n - 3)).fam = 0) (h6 : 6 ≤ n)
    (i : ℕ) (hi : i < 32) : max (chv σ n ⟨0, smul 128 (pieceF (isSS0 ++ isSS1) (wordPiece i).1), (wordPiece i).2⟩) 0 =
      128 * B ((if i < 15 then (tok (n - 3)).pay.testBit i else if i < 30 then (tok (n - 2)).pay.testBit (i - 15) else (tok (n - 1)).pay.testBit (i - 30)) = true) := by
  have nV : (tok n).fam ≠ 0 := by omega
  unfold wordPiece
  by_cases h15 : i < 15
  · rw [show Nat.blt i 15 = true by simpa [Nat.blt_eq] using h15, Bool.cond_true]
    simp only [h15, ite_true]
    exact opened (k := 3) (by rw [piece_else T hn h15 nV, T.fSS hn, B_true h]) (piece_at_V T (by omega) h15 h3 (marks_at_V T (by omega) h3).2.2) (Or.inr (Or.inr rfl))
  · rw [blt_no h15, Bool.cond_false]
    by_cases h30 : i < 30
    · rw [show Nat.blt i 30 = true by simpa [Nat.blt_eq] using h30, Bool.cond_true]
      simp only [h15, h30, ite_true, ite_false]
      exact opened (k := 2) (by rw [piece_else T hn (by omega) nV, T.fSS hn, B_true h]) (piece_at_V T (by omega) (by omega) h2 (marks_at_V T (by omega) h2).2.2)
        (Or.inr (Or.inl rfl))
    · rw [blt_no h30, Bool.cond_false]
      simp only [h15, h30, ite_false]
      exact opened (k := 1) (by rw [piece_else T hn (by omega) nV, T.fSS hn, B_true h]) (piece_at_V T (by omega) (by omega) h1 (marks_at_V T (by omega) h1).2.2)
        (Or.inl rfl)

/-- the second block stays empty at a token that is not the end of a merged word -/
theorem spell_ram_none (h : (tok n).fam = 13 ∨ (tok n).fam = 14) (i : ℕ) (hi : i < 32) :
    max (chv σ n ⟨0, smul 128 (pieceF (isSS0 ++ isSS1) (wordPiece i).1), (wordPiece i).2⟩) 0 = 0 := by
  have nV : (tok n).fam ≠ 0 := by omega
  have ns : ¬((tok n).fam = 15 ∨ (tok n).fam = 16) := by omega
  unfold wordPiece
  by_cases h15 : i < 15
  · rw [show Nat.blt i 15 = true by simpa [Nat.blt_eq] using h15, Bool.cond_true]
    exact closed (k := 3) (by rw [piece_else T hn h15 nV, T.fSS hn, B_false ns]) (piece_nonneg T _ i h15).2.2 (Or.inr (Or.inr rfl))
  · rw [blt_no h15, Bool.cond_false]
    by_cases h30 : i < 30
    · rw [show Nat.blt i 30 = true by simpa [Nat.blt_eq] using h30, Bool.cond_true]
      exact closed (k := 2) (by rw [piece_else T hn (by omega) nV, T.fSS hn, B_false ns]) (piece_nonneg T _ (i - 15) (by omega)).2.2 (Or.inr (Or.inl rfl))
    · rw [blt_no h30, Bool.cond_false]
      exact closed (k := 1) (by rw [piece_else T hn (by omega) nV, T.fSS hn, B_false ns]) (piece_nonneg T _ (i - 30) (by omega)).2.2 (Or.inl rfl)

end

end Chip
