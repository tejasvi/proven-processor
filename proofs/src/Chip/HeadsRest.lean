/-
Chip.HeadsRest: the tables that a run without digit operations changes only through quotient digits: the quotient digits themselves, the digit file and
the text buffer.  The digit file and the text buffer stay the loaded ones.  The tables of the quotient hold some digits, those of the last
division; what they show is always a row of bits.
-/
import Chip.HeadsQuo

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the tables of the quotient hold some digits, and the states of the two other tables are the loaded ones -/
structure Rest (S : States) (n : ℕ) : Prop where
  quo : ∃ g : ℕ → ℕ, (∀ d, g d < 16) ∧ QuoRows S n g
  dig : ∀ j, j < 8 → ∀ x, x < 2 → S 11 j x n = S 11 j x 2
  txt : ∀ x, x < 2 → S 19 0 x n = S 19 0 x 2

/-- what is loaded -/
theorem rest_start {E : M.Env} {s0 : M.State} {S : States} (L : Loaded E s0 S) : Rest S 2 :=
  ⟨L.quo, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem digNext_lt {g : ℕ → ℕ} (h : ∀ d, g d < 16) (t : Tok) (j : ℕ) : ∀ d, digNext g t j d < 16 := by
  intro d; unfold digNext; split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · exact h d

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} {n : ℕ}

/-- one more token that is no digit of a digit operation -/
theorem rest_next (T : Trace tok σ S) (hn : 3 ≤ n) (h : Rest S (n - 1)) (h11 : (tok n).fam ≠ 11) {j : ℕ} (hj : ∀ m, m < 66 → σ n (jtId m) = B (m < j))
    (hs : ∀ r, r < 8 → Bool01 (σ n) (dim (seldId r))) (ha : Bool01 (σ n) armed) : Rest S n := by
  obtain ⟨g, g16, hg⟩ := h.quo
  refine ⟨⟨_, digNext_lt g16 (tok n) j, quo_step T hn hg hj⟩, fun k hk x hx => ?_, fun x hx => ?_⟩
  · rw [dig_step T hn h11 (fun r hr => by have := (hs r hr).lit; rwa [ev_dim] at this) hk hx]; exact h.dig k hk x hx
  · rw [text_step T hn ha hx]; exact h.txt x hx

/-- one more token of a base instruction -/
theorem rest_step (T : Trace tok σ S) (hn : 3 ≤ n) (h : Rest S (n - 1)) (_ : (tok n).fam ≠ 9) (_ : (tok n).fam ≠ 10) (h11 : (tok n).fam ≠ 11)
    {j : ℕ} (hj : ∀ m, m < 66 → σ n (jtId m) = B (m < j)) (hs : ∀ r, r < 8 → Bool01 (σ n) (dim (seldId r)))
    (ha : Bool01 (σ n) armed) : Rest S n := rest_next T hn h h11 hj hs ha

/-- the quotient register shows bits at every position; `j - v - 1` is the number of digits so far, by the marks -/
theorem quo_bits (T : Trace tok σ S) (hn : 3 ≤ n) (h : Rest S n) {j v : ℕ} (hd : ∀ d, 1 ≤ d → d ≤ 8 → σ n (ndId d) = B (j = v + 1 + d)) :
    ∀ i, i < 32 → Bool01 (σ n) (Chip.quo i) := by
  obtain ⟨g, _, hg⟩ := h.quo
  exact quo_bool T hn hg (nd := j - v - 1) fun d h1 h2 => by rw [hd d h1 h2]; exact B_congr (by omega)

/-- the second port of the digit file reads 0 when no row is chosen -/
theorem dig_zero (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (_ : Loaded E s0 S) (hn : 3 ≤ n) (_ : Rest S n)
    (hq : ∀ r, r < 128 → σ n (qrId r) = 0) : ∀ r b, r < 8 → b < 4 → ev (σ n) (digF 2 r b) = 0 := dig2_zero T hn hq

/-- the first port of the digit file reads bits: those of the digits in the row of the present place -/
theorem dig_bits (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (hn : 3 ≤ n) (h : Rest S n) {j : ℕ}
    (hj : ∀ m, m < 66 → σ n (jtId m) = B (m < j)) : ∀ r b, r < 8 → b < 4 → Bool01 (σ n) (digF 1 r b) :=
  dig1_bool T hn hj fun k hk x hx r hr => by rw [h.dig k (by omega) x hx]; exact L.dig k (by omega) x hx r hr

/-- the text buffer reads bits, and the word at the address if this lies in the buffer -/
theorem text_read (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (hn : 3 ≤ n) (h : Rest S n)
    {e : ℕ} (he : Bits (σ n) EA 32 e) (_ : e < 2 ^ 32) :
    (∀ i, i < 32 → Bool01 (σ n) (tmem i)) ∧ (32768 ≤ e → e < 34816 → Bits (σ n) tmem 32 (E.text ((e - 32768) / 4)).toNat) :=
  ⟨text_bool T L hn h.txt he, fun h1 h2 => text_word T L hn h.txt he h1 h2⟩

end

end Chip
