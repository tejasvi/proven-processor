/-
Chip.Rows: the rows of the vocabulary.  The published embedding table has 478,656 rows: 248,320 of the original model, 230,324 of the machine's
own tokens, and 12 unused ones.  In the 1,408 machine columns every stored number is given here by a short definition, as its 16-bit pattern.  For a
machine token the row spells the token; for a token of the text it holds the first 16 bytes of its spelling, so any text table fits in.
-/
import Chip.Exit
import Chip.Circuit
import Chip.Trace
import Chip.Known

open scoped BigOperators

namespace Chip

open M (Tok)

/-! ### the numbers of the machine's tokens -/

/-- the number of the first token of each family; the families from 12 on are single tokens -/
def famBase (f : ℕ) : ℕ :=
  if f < 3 then 32768 * f else if f = 3 then 98304 else if f = 4 then 98308 else if f = 5 then 163844 else if f = 6 then 229380 else if f = 7 then 229892
  else if f = 8 then 229900 else if f = 9 then 229916 else if f = 10 then 229932 else if f = 11 then 230060 else 230316 + (f - 12)

/-- the number of a token among the machine's tokens -/
def tokId (t : Tok) : ℕ := famBase t.fam + t.pay

/-- the token with a given number -/
def tokOf (i : ℕ) : Tok :=
  if i < 98304 then ⟨i / 32768, i % 32768⟩ else if i < 98308 then ⟨3, i - 98304⟩ else if i < 163844 then ⟨4, i - 98308⟩
  else if i < 229380 then ⟨5, i - 163844⟩ else if i < 229892 then ⟨6, i - 229380⟩ else if i < 229900 then ⟨7, i - 229892⟩
  else if i < 229916 then ⟨8, i - 229900⟩ else if i < 229932 then ⟨9, i - 229916⟩ else if i < 230060 then ⟨10, i - 229932⟩
  else if i < 230316 then ⟨11, i - 230060⟩ else ⟨12 + (i - 230316), 0⟩

theorem famBase_step : ∀ f, f < 20 → famBase f + famSize f = famBase (f + 1) := by decide

theorem tokId_lt {t : Tok} (h : Known t) : tokId t < 230324 := by
  obtain ⟨f, p⟩ := t
  obtain ⟨h1, h2⟩ := h
  have h1 : f < 20 := h1
  have h2 : p < famSize f := h2
  show famBase f + p < 230324
  have e : ∀ f, f < 20 → famBase f + famSize f ≤ 230324 := by decide
  have := e f h1
  omega

theorem tokOf_tokId {t : Tok} (h : Known t) : tokOf (tokId t) = t := by
  obtain ⟨f, p⟩ := t
  obtain ⟨h1, h2⟩ := h
  have h1 : f < 20 := h1
  have h2 : p < famSize f := h2
  show tokOf (famBase f + p) = ⟨f, p⟩
  have mk : ∀ {a b c d : ℕ}, a = c → b = d → (⟨a, b⟩ : Tok) = ⟨c, d⟩ := fun h h' => by rw [h, h']
  unfold tokOf
  by_cases c : f < 3
  · rw [show famBase f = 32768 * f by unfold famBase; rw [ite_eq_left c]]
    rw [show famSize f = 32768 by unfold famSize; rw [ite_eq_left c]] at h2
    rw [ite_eq_left (by omega)]; exact mk (by omega) (by omega)
  by_cases c3 : f = 3
  · subst c3; rw [show famBase 3 = 98304 from rfl]; rw [show famSize 3 = 4 from rfl] at h2
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact mk rfl (by omega)
  by_cases c4 : f = 4
  · subst c4; rw [show famBase 4 = 98308 from rfl]; rw [show famSize 4 = 65536 from rfl] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact mk rfl (by omega)
  by_cases c5 : f = 5
  · subst c5; rw [show famBase 5 = 163844 from rfl]; rw [show famSize 5 = 65536 from rfl] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact mk rfl (by omega)
  by_cases c6 : f = 6
  · subst c6; rw [show famBase 6 = 229380 from rfl]; rw [show famSize 6 = 512 from rfl] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; exact mk rfl (by omega)
  by_cases c7 : f = 7
  · subst c7; rw [show famBase 7 = 229892 from rfl]; rw [show famSize 7 = 8 from rfl] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact mk rfl (by omega)
  by_cases c8 : f = 8
  · subst c8; rw [show famBase 8 = 229900 from rfl]; rw [show famSize 8 = 16 from rfl] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    exact mk rfl (by omega)
  by_cases c9 : f = 9
  · subst c9; rw [show famBase 9 = 229916 from rfl]; rw [show famSize 9 = 16 from rfl] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    exact mk rfl (by omega)
  by_cases c10 : f = 10
  · subst c10; rw [show famBase 10 = 229932 from rfl]; rw [show famSize 10 = 128 from rfl] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact mk rfl (by omega)
  by_cases c11 : f = 11
  · subst c11; rw [show famBase 11 = 230060 from rfl]; rw [show famSize 11 = 256 from rfl] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact mk rfl (by omega)
  · have b : ∀ f, f < 20 → 12 ≤ f → famBase f = 230316 + (f - 12) ∧ famSize f = 1 := by decide
    obtain ⟨b1, b2⟩ := b f h1 (by omega)
    rw [b1]; rw [b2] at h2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    exact mk (by omega) (by omega)

/-- different tokens have different numbers -/
theorem tokId_inj {t t' : Tok} (h : Known t) (h' : Known t') (e : tokId t = tokId t') : t = t' := by
  rw [← tokOf_tokId h, ← tokOf_tokId h', e]

theorem tokOf_known {i : ℕ} (h : i < 230324) : Known (tokOf i) ∧ tokId (tokOf i) = i := by
  unfold tokOf
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  · have : i / 32768 < 3 := by omega
    refine ⟨⟨by simp only; omega, by simp only [famSize, this, ite_true]; omega⟩, ?_⟩
    unfold tokId famBase
    simp only [this, ite_true]; omega
  all_goals
    first
    | exact ⟨⟨by norm_num, by simp [famSize]; omega⟩, by simp [tokId, famBase]; omega⟩
    | (obtain ⟨k, hk, rfl⟩ : ∃ k, k < 8 ∧ i = 230316 + k := ⟨i - 230316, by omega, by omega⟩
       rw [Nat.add_sub_cancel_left]
       interval_cases k <;> decide)

/-! ### the stored patterns -/

/-- the 16-bit patterns of 0 and 1, and of 128 and -128 -/
def bitP (b : Bool) : ℕ := bif b then 16256 else 0
def signP (b : Bool) : ℕ := bif b then 17152 else 49920

theorem val_bitP (b : Bool) : val16 (bitP b) = B (b = true) := by
  unfold val16
  cases b
  · rw [show ival (bitP false) = 0 by decide +kernel]; simp [B]
  · rw [show ival (bitP true) = 2 ^ 133 by decide +kernel]; push_cast; norm_num [B]
theorem val_signP (b : Bool) : val16 (signP b) = 128 * (2 * B (b = true) - 1) := by
  unfold val16
  cases b
  · rw [show ival (signP false) = -(2 ^ 140) by decide +kernel]; push_cast; norm_num [B]
  · rw [show ival (signP true) = 2 ^ 140 by decide +kernel]; push_cast; norm_num [B]
theorem val_zero : val16 0 = 0 := by unfold val16; rw [show ival 0 = 0 by decide +kernel]; simp
theorem val_neg : val16 49024 = -1 := by unfold val16; rw [show ival 49024 = -(2 ^ 133) by decide +kernel]; push_cast; norm_num
theorem val_tau : val16 11136 = 1 / 2 ^ 40 := by unfold val16; rw [show ival 11136 = 2 ^ 93 by decide +kernel]; push_cast; norm_num
theorem val_big : val16 21376 = 2 ^ 40 := by unfold val16; rw [show ival 21376 = 2 ^ 173 by decide +kernel]; push_cast; norm_num

/-! ### one row -/

/-- the pattern that the row of the machine token `t` holds for value `v`: the mark of its family, its payload under that family, the number of the
quotient digit that comes next, its own code, and the two marks of a machine token -/
def chipPat (t : Tok) (v : ℕ) : ℕ :=
  if v = 0 then 16256
  else if v ≤ 20 then bitP (Nat.beq t.fam (v - 1))
  else if v < 36 then bitP (Nat.beq t.fam 0 && t.pay.testBit (v - 21))
  else if v < 51 then bitP (Nat.beq t.fam 1 && t.pay.testBit (v - 36))
  else if v < 66 then bitP (Nat.beq t.fam 2 && t.pay.testBit (v - 51))
  else if v < 68 then bitP (Nat.beq t.fam 3 && t.pay.testBit (v - 66))
  else if v < 84 then bitP (Nat.beq t.fam 4 && t.pay.testBit (v - 68))
  else if v < 100 then bitP (Nat.beq t.fam 5 && t.pay.testBit (v - 84))
  else if v < 109 then bitP (Nat.beq t.fam 6 && t.pay.testBit (v - 100))
  else if v < 116 then bitP (Nat.beq t.fam 10 && t.pay.testBit (v - 109))
  else if v < 124 then bitP (Nat.beq t.fam 11 && t.pay.testBit (v - 116))
  else if v < 132 then bitP ((Nat.beq t.fam 9 && Nat.beq t.pay (v - 124)) || (Nat.beq t.fam 10 && Nat.beq (t.pay / 16 + 1) (v - 124)))
  else if v < 137 then signP (t.fam.testBit (v - 132))
  else if v < 153 then signP (t.pay.testBit (v - 137))
  else if v = 154 then 16256
  else if v = 155 then 49024
  else 0

/-- the byte that a text token stands for when the machine prints it, or 256 to 259 for four marks of the conversation; none for the other tokens -/
def echo (q : ℕ) : Option ℕ :=
  if q < 94 then some (q + 33) else if q < 106 then some (q + 67) else if q < 188 then some (q + 68) else if q < 221 then some (q - 188)
  else if q < 255 then some (q - 94) else if q = 255 then some 173 else if 248066 ≤ q ∧ q < 248070 then some (q - 247810) else none

/-- the pattern that the row of the text token `q` holds for value `v`: its first 16 bytes, given as one number `txt q`, the marks of the begin and the end
of a tool call, the mark of the text, a small number that lets the original model speak, and the code of a printable token -/
def textPat (txt : ℕ → ℕ) (q v : ℕ) : ℕ :=
  if v = 0 then 16256
  else if v < 132 then 0
  else if v < 153 then (match echo q with | none => 0 | some p => signP (codeBit 20 p (v - 132)))
  else if v = 153 then 16256
  else if v = 154 then 0
  else if v = 155 then 11136
  else if v = 156 then bitP (Nat.beq q 248058)
  else if v = 157 then bitP (Nat.beq q 248059)
  else if v < 286 then bitP ((txt q).testBit (v - 158))
  else 0

/-- The stored pattern of row `r` in machine column `c`.  `txt` gives the first 16 bytes of each text token as one number, lowest byte first.  Every row
of a token holds 2^40 in the first 62 columns; a column that no value uses holds 0; the twelve rows behind the last token are 0. -/
def vrow (txt : ℕ → ℕ) (r c : ℕ) : ℕ :=
  if 478644 ≤ r then 0
  else if c < 62 then 21376
  else
    let v := T0.own 1 c
    if v = 4095 then 0 else if r < 248320 then textPat txt r v else chipPat (tokOf (r - 248320)) v

/-! ### what the rows mean -/

/-- the numbers of the values at a token of the text -/
def textFeat (txt : ℕ → ℕ) (q : ℕ) : Val := fun v => val16 (textPat txt q v)

/-- the stored row of a machine token holds the numbers that a run starts from -/
theorem val_chip (t : Tok) (v : ℕ) : val16 (chipPat t v) = feat t v := by
  have beq : ∀ a b : ℕ, (Nat.beq a b = true) ↔ a = b := fun a b => by rw [Nat.beq_eq]
  have one : val16 16256 = 1 := by have := val_bitP true; simpa [bitP, B] using this
  unfold chipPat feat
  by_cases h0 : v = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact one
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : v ≤ 20
  · rw [ite_eq_left h1, ite_eq_left h1]
    rw [val_bitP]; exact B_congr (beq _ _)
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : v < 36
  · rw [ite_eq_left h2, ite_eq_left h2]
    rw [val_bitP]; exact B_congr (by rw [Bool.and_eq_true, beq]; rfl)
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : v < 51
  · rw [ite_eq_left h3, ite_eq_left h3]
    rw [val_bitP]; exact B_congr (by rw [Bool.and_eq_true, beq]; rfl)
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : v < 66
  · rw [ite_eq_left h4, ite_eq_left h4]
    rw [val_bitP]; exact B_congr (by rw [Bool.and_eq_true, beq]; rfl)
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : v < 68
  · rw [ite_eq_left h5, ite_eq_left h5]
    rw [val_bitP]; exact B_congr (by rw [Bool.and_eq_true, beq]; rfl)
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h6 : v < 84
  · rw [ite_eq_left h6, ite_eq_left h6]
    rw [val_bitP]; exact B_congr (by rw [Bool.and_eq_true, beq]; rfl)
  rw [ite_eq_right h6, ite_eq_right h6]
  by_cases h7 : v < 100
  · rw [ite_eq_left h7, ite_eq_left h7]
    rw [val_bitP]; exact B_congr (by rw [Bool.and_eq_true, beq]; rfl)
  rw [ite_eq_right h7, ite_eq_right h7]
  by_cases h8 : v < 109
  · rw [ite_eq_left h8, ite_eq_left h8]
    rw [val_bitP]; exact B_congr (by rw [Bool.and_eq_true, beq]; rfl)
  rw [ite_eq_right h8, ite_eq_right h8]
  by_cases h9 : v < 116
  · rw [ite_eq_left h9, ite_eq_left h9]
    rw [val_bitP]; exact B_congr (by rw [Bool.and_eq_true, beq]; rfl)
  rw [ite_eq_right h9, ite_eq_right h9]
  by_cases h10 : v < 124
  · rw [ite_eq_left h10, ite_eq_left h10]
    rw [val_bitP]; exact B_congr (by rw [Bool.and_eq_true, beq]; rfl)
  rw [ite_eq_right h10, ite_eq_right h10]
  by_cases h11 : v < 132
  · rw [ite_eq_left h11, ite_eq_left h11]
    rw [val_bitP]; exact B_congr (by rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq, beq, beq, beq]; rfl)
  rw [ite_eq_right h11, ite_eq_right h11]
  by_cases h12 : v < 137
  · rw [ite_eq_left h12, ite_eq_left h12]
    rw [val_signP]
  rw [ite_eq_right h12, ite_eq_right h12]
  by_cases h13 : v < 153
  · rw [ite_eq_left h13, ite_eq_left h13]
    rw [val_signP]
  rw [ite_eq_right h13, ite_eq_right h13]
  by_cases h14 : v = 154
  · rw [ite_eq_left h14, ite_eq_left h14]
    exact one
  rw [ite_eq_right h14, ite_eq_right h14]
  by_cases h15 : v = 155
  · rw [ite_eq_left h15, ite_eq_left h15]
    exact val_neg
  rw [ite_eq_right h15, ite_eq_right h15]
  exact val_zero

/-- Row `248320 + i` of the table, for the token `t` with number `i`: in front of the machine's first layer the columns hold the numbers of the token's
values, the constant in the first 62 and 0 where no value stands. -/
theorem row_chip (txt : ℕ → ℕ) {t : Tok} (h : Known t) : Holds (T0.own 1) (fun c => val16 (vrow txt (248320 + tokId t) c)) (feat t) := by
  have lt := tokId_lt h
  have e : ∀ c, ¬c < 62 → vrow txt (248320 + tokId t) c = if T0.own 1 c = 4095 then 0 else chipPat t (T0.own 1 c) := by
    intro c hc
    unfold vrow
    rw [ite_eq_right (by omega), ite_eq_right hc]
    simp only [show ¬248320 + tokId t < 248320 by omega, ite_false, Nat.add_sub_cancel_left, tokOf_tokId h]
  refine ⟨by simp [feat], fun s hs => ?_, fun s hs => ?_⟩
  · show val16 (vrow txt (248320 + tokId t) s) = _
    unfold vrow
    rw [ite_eq_right (by omega), ite_eq_left hs, val_big]
  · show val16 (vrow txt (248320 + tokId t) s) = _
    rw [e s (by omega)]
    by_cases hv : T0.own 1 s = 4095
    · rw [ite_eq_left hv, hv, val_zero]; simp [feat]
    · rw [ite_eq_right hv, val_chip]

/-- The same for the row of a text token. -/
theorem row_text (txt : ℕ → ℕ) {q : ℕ} (h : q < 248320) : Holds (T0.own 1) (fun c => val16 (vrow txt q c)) (textFeat txt q) := by
  have one : val16 16256 = 1 := by have := val_bitP true; simpa [bitP, B] using this
  refine ⟨by simp [textFeat, textPat, one], fun s hs => ?_, fun s hs => ?_⟩
  · show val16 (vrow txt q s) = _
    unfold vrow
    rw [ite_eq_right (by omega), ite_eq_left hs, val_big]
  · show val16 (vrow txt q s) = _
    unfold vrow textFeat
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [h, ite_true]
    by_cases hv : T0.own 1 s = 4095
    · rw [ite_eq_left hv, hv]; simp [textPat]
    · rw [ite_eq_right hv]

/-- the rows behind the last token are 0 -/
theorem row_unused (txt : ℕ → ℕ) {r : ℕ} (h : 478644 ≤ r) (c : ℕ) : vrow txt r c = 0 := by unfold vrow; rw [ite_eq_left h]

/-- the code columns of a machine token's row -/
theorem feat_code (t : Tok) (i : ℕ) (hi : i < 21) : feat t (132 + i) = 128 * (2 * B (codeBit t.fam t.pay i = true) - 1) := by
  unfold feat
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases h5 : i < 5
  · have e : codeBit t.fam t.pay i = t.fam.testBit i := by unfold codeBit; rw [ite_eq_left h5]
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, e]
  · have e : codeBit t.fam t.pay i = t.pay.testBit (i - 5) := by unfold codeBit; rw [ite_eq_right h5]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 132 + i - 137 = i - 5 by omega, e]

/-- the code columns of a text row -/
theorem val_echo (txt : ℕ → ℕ) (q i : ℕ) (hi : i < 21) : val16 (textPat txt q (132 + i)) =
    match echo q with | none => 0 | some p => 128 * (2 * B (codeBit 20 p i = true) - 1) := by
  unfold textPat
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  generalize echo q = e
  cases e with
  | none => exact val_zero
  | some p => exact val_signP (codeBit 20 p i)

/-- the numbers that a row gives to the values: for a text token, for a machine token, and 0 for the rows behind the last token -/
def rowFeat (txt : ℕ → ℕ) (r : ℕ) : Val := if r < 248320 then textFeat txt r else if r < 478644 then feat (tokOf (r - 248320)) else fun _ => 0

theorem row_holds (txt : ℕ → ℕ) {r : ℕ} (h : r < 478644) : Holds (T0.own 1) (fun c => val16 (vrow txt r c)) (rowFeat txt r) := by
  unfold rowFeat
  by_cases hr : r < 248320
  · rw [ite_eq_left hr]; exact row_text txt hr
  · rw [ite_eq_right hr, ite_eq_left h]
    obtain ⟨k, e⟩ := tokOf_known (i := r - 248320) (by omega)
    have := row_chip txt k
    rwa [e, show 248320 + (r - 248320) = r by omega] at this

/-- every row, of the text or of the machine, may stand before the start of a run -/
theorem row_before (txt : ℕ → ℕ) (r : ℕ) : Before (rowFeat txt r) := by
  unfold rowFeat
  by_cases hr : r < 248320
  · rw [ite_eq_left hr]
    left
    intro v h1 h2
    unfold textFeat textPat
    rw [ite_eq_right (by omega), ite_eq_left h2, val_zero]
  · rw [ite_eq_right hr]
    by_cases hr' : r < 478644
    · rw [ite_eq_left hr']; right; exact ⟨_, fun v _ _ => rfl⟩
    · rw [ite_eq_right hr']; left; intro v _ _; rfl

end Chip
