/-
Chip.Next: the next token of the published model at one position of a run of its eleven machine layers.  The rows of the vocabulary start the run, and the row with
the strictly greatest score behind the 32 original layers is the row of the token that the machine tells.
-/
import Chip.Say
import Chip.NetTrace

open scoped BigOperators

namespace Chip

open M (Tok)

/-! ### the vocabulary rows start a run -/

/-- the machine columns of vocabulary row `r` -/
def rowCol (txt : ℕ → ℕ) (r : ℕ) : Col := fun s => val16 (vrow txt r s)

/-- every row of a token has the constant columns and nothing in the columns without a value -/
theorem rowBase_vrow (txt : ℕ → ℕ) {r : ℕ} (h : r < 478644) : RowBase (rowCol txt r) := by
  have H := row_holds txt h
  refine ⟨H.cst, fun s hs h' => ?_⟩
  show val16 (vrow txt r s) = 0
  unfold vrow
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [h', ite_true]
  exact val_zero

/-- before the first part every value of a token stands in its own column -/
theorem slot_tok : ∀ v, 0 < v → v < 286 → T0.own 1 (T0.slot v) = v ∧ 62 ≤ T0.slot v := by
  have h : (List.range 286).all (fun v => Nat.beq v 0 || (Nat.beq (T0.own 1 (T0.slot v)) v && Nat.ble 62 (T0.slot v))) = true := by decide +kernel
  intro v h0 h1
  have := List.all_eq_true.mp h v (List.mem_range.mpr h1)
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with h | ⟨a, b⟩
  · have := Nat.eq_of_beq_eq_true h; omega
  · exact ⟨Nat.eq_of_beq_eq_true a, Nat.le_of_ble_eq_true b⟩

/-- the number that a row gives to a value stands in the column of this value -/
theorem row_value (txt : ℕ → ℕ) {r : ℕ} (h : r < 478644) {v : ℕ} (h0 : 0 < v) (h1 : v < 286) : rowCol txt r (T0.slot v) = rowFeat txt r v := by
  obtain ⟨a, b⟩ := slot_tok v h0 h1
  have := (row_holds txt h).col (T0.slot v) b
  rw [a] at this; exact this

/-- the row of a machine token holds its values -/
theorem row_tok (txt : ℕ → ℕ) {t : Tok} (ht : Known t) {v : ℕ} (h0 : 0 < v) (h1 : v < 286) : rowCol txt (248320 + tokId t) (T0.slot v) = feat t v := by
  have lt := tokId_lt ht
  rw [row_value txt (by omega) h0 h1]
  unfold rowFeat
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, tokOf_tokId ht]

/-- any token, of the text or of the machine, may stand at the three positions before the start -/
theorem row_early (txt : ℕ → ℕ) {r : ℕ} (h : r < 478644) :
    RowBase (rowCol txt r) ∧ Before fun v => if v = 0 then 1 else rowCol txt r (T0.slot v) := by
  have B0 := row_before txt r
  have e : ∀ v, 0 < v → v < 286 → (if v = 0 then (1 : ℚ) else rowCol txt r (T0.slot v)) = rowFeat txt r v := fun v h0 h1 => by
    rw [ite_eq_right (by omega), row_value txt h h0 h1]
  refine ⟨rowBase_vrow txt h, ?_⟩
  rcases B0 with B0 | ⟨t, B0⟩
  · left; intro v h1 h2; exact (e v h1 (by omega)).trans (B0 v h1 h2)
  · right; exact ⟨t, fun v h1 h2 => (e v h1 (by omega)).trans (B0 v h1 h2)⟩

/-! ### the next token -/

/-- The next token of the language model at a machine token `t₀`.  `y l` is the stream of the machine columns before part `l` of the eleven layers, which starts with
the vocabulary row of `t₀`; its original columns are 0.  If the last part tells token `t`, then after the 32 original layers, the last norm and the output head the row
of `t` has the strictly greatest score of all 478,656 rows. -/
theorem position_next (D : DataOk) {txt : ℕ → ℕ} {t₀ : Tok} (h₀ : Known t₀) {y : ℕ → Col} (E : Early (rowCol txt (248320 + tokId t₀)) y) {o : Prop} [Decidable o]
    (ho : sig T0 y 1 ownerId = B o) {t : Tok} (T : Tells (sig T0 y 1) t) (ht : Known t) {O : Out} (hO : Stored txt O)
    {Ls : List (Layer × (ℝ → ℝ) × (ℝ → ℝ))} (hL : ∀ l ∈ Ls, Muted l.1 ∧ Shuts l.2.1) {w : Stream} (hp : PassAll Ls (behind (y 23)) w) {n : ℝ} (hn : NormOf w n) :
    62 ≤ n ∧ ∀ r, r < 478656 → r ≠ 248320 + tokId t → score O n w r + 256 * n < score O n w (248320 + tokId t) := by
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
  refine says_next H (by simp [sig]) (E.ff 22 (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ ?_ ho T ht hO hL hp hn
  · unfold isText; rw [ev_dim, val 153 (by norm_num) (by norm_num)]; simp [feat]
  · unfold muF; rw [ev_dim, val 154 (by norm_num) (by norm_num)]; simp [feat]
  · show sig T0 y 1 155 = -1
    rw [val 155 (by norm_num) (by norm_num)]; simp [feat]

end Chip
