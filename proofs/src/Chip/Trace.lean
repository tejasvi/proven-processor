/-
Chip.Trace: a run of the exact machine on tokens.  Position 3 holds the start token; the positions 0 to 2 before it are arbitrary tokens.
Every later position holds one machine token.  The values at a position are the numbers of the token's embedding row, the values of the
feed-forward nodes, and what the attention heads read from their states.
-/
import Chip.Table
import Chip.Machine

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the number that the embedding row of token `t` gives to value `v` (values made before the first layer; 0 for all others) -/
def feat (t : Tok) (v : ℕ) : ℚ :=
  if v = 0 then 1
  else if v ≤ 20 then B (t.fam = v - 1)
  else if v < 36 then B (t.fam = M.fV ∧ t.pay.testBit (v - 21) = true)
  else if v < 51 then B (t.fam = M.fF0 ∧ t.pay.testBit (v - 36) = true)
  else if v < 66 then B (t.fam = M.fF1 ∧ t.pay.testBit (v - 51) = true)
  else if v < 68 then B (t.fam = M.fF2 ∧ t.pay.testBit (v - 66) = true)
  else if v < 84 then B (t.fam = M.fJ ∧ t.pay.testBit (v - 68) = true)
  else if v < 100 then B (t.fam = M.fR ∧ t.pay.testBit (v - 84) = true)
  else if v < 109 then B (t.fam = M.fBYTE ∧ t.pay.testBit (v - 100) = true)
  else if v < 116 then B (t.fam = M.fQD ∧ t.pay.testBit (v - 109) = true)
  else if v < 124 then B (t.fam = M.fBD ∧ t.pay.testBit (v - 116) = true)
  else if v < 132 then B ((t.fam = M.fQS ∧ t.pay = v - 124) ∨ (t.fam = M.fQD ∧ t.pay / 16 + 1 = v - 124))
  else if v < 137 then 128 * (2 * B (t.fam.testBit (v - 132) = true) - 1)
  else if v < 153 then 128 * (2 * B (t.pay.testBit (v - 137) = true) - 1)
  else if v = 154 then 1
  else if v = 155 then -1
  else 0

/-- the values that come from the embedding and are not overwritten later -/
def fromTok (v : ℕ) : Prop := v < 286 ∧ ¬(132 ≤ v ∧ v < 153) ∧ v ≠ 155

/-- One of the three positions before the start: a token of the text, or no token at all (the marks and payload bits of the machine's tokens are 0), or any token of the machine. -/
def Before (σ : Val) : Prop := (∀ v, 1 ≤ v → v < 132 → σ v = 0) ∨ ∃ t : Tok, ∀ v, 1 ≤ v → v < 132 → σ v = feat t v

/-- the marks of families are 0 or 1, at most one of them is 1, and the payload bits of a value piece come with its mark -/
theorem Before.marks {σ : Val} (h : Before σ) : ∃ f : ℕ, (∀ k, k < 20 → σ (k + 1) = B (f = k)) ∧ ∀ i, i < 15 → ∃ b : Bool, σ (21 + i) = B (f = 0 ∧ b = true) := by
  rcases h with h | ⟨t, h⟩
  · exact ⟨20, fun k hk => by rw [h _ (by omega) (by omega), B_false (by omega)], fun i hi => ⟨false, by rw [h _ (by omega) (by omega), B_false (by simp)]⟩⟩
  · refine ⟨t.fam, fun k hk => ?_, fun i hi => ⟨t.pay.testBit i, ?_⟩⟩
    · rw [h _ (by omega) (by omega)]; unfold feat
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact B_congr (by simp)
    · rw [h _ (by omega) (by omega)]; unfold feat
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 21 + i - 21 = i by omega]; rfl

theorem Before.piece {σ : Val} (h : Before σ) (i : ℕ) (hi : i < 15) : ev σ (pV i) ≤ ev σ isV := by
  obtain ⟨f, h1, h2⟩ := h.marks
  obtain ⟨b, hb⟩ := h2 i hi
  unfold pV isV
  rw [ev_dim, ev_dim, hb, h1 0 (by norm_num)]
  by_cases hf : f = 0
  · rw [B_true hf]; exact B_le_one _
  · rw [B_false hf, B_false fun x => hf x.1]

theorem Before.kinds {σ : Val} (h : Before σ) : 0 ≤ ev σ isV ∧ 0 ≤ ev σ isF1 ∧ 0 ≤ ev σ isF2 ∧ 0 ≤ ev σ isSS0 ∧ 0 ≤ ev σ isSS1 := by
  obtain ⟨f, h1, _⟩ := h.marks
  unfold isV isF1 isF2 isSS0 isSS1
  simp only [ev_dim]
  exact ⟨by rw [h1 0 (by norm_num)]; exact B_nonneg _, by rw [h1 2 (by norm_num)]; exact B_nonneg _, by rw [h1 3 (by norm_num)]; exact B_nonneg _,
    by rw [h1 15 (by norm_num)]; exact B_nonneg _, by rw [h1 16 (by norm_num)]; exact B_nonneg _⟩

/-- the feed-forward parts whose nodes are written out in `Nodes`, with their node lists -/
def nodesOf : ℕ → List Node
  | 2 => nodes2
  | 4 => nodes4
  | 8 => nodes8
  | 10 => nodes10
  | 12 => nodes12
  | 14 => nodes14
  | 16 => nodes16
  | 18 => nodes18
  | 20 => nodes20
  | _ => []

/-- the values that one attention part adds up; the sums over two parts have a number for the half sum -/
def madeBy : ℕ → ℕ → Prop
  | 1, v => (286 ≤ v ∧ v < 305) ∨ v = 437 ∨ v = 438
  | 3, v => v = 440
  | 5, v => 2918 ≤ v ∧ v < 2922
  | 9, v => 761 ≤ v ∧ v < 889
  | 11, v => 1087 ≤ v ∧ v < 1151
  | 13, v => 2922 ≤ v ∧ v < 2954
  | 17, v => 2721 ≤ v ∧ v < 2725
  | 19, v => 2757 ≤ v ∧ v < 2789
  | _, _ => False

/-- A run: tokens, values and states.  `tok n` is the token at position `n ≥ 3`; `S l j x n` the state of value head `x` of key head `j` in attention
part `l` after position `n`. -/
structure Trace (tok : ℕ → Tok) (σ : Vals) (S : States) : Prop where
  go : tok 3 = ⟨M.fGO, 0⟩
  start : ∀ n, n < 3 → Before (σ n)
  feat : ∀ n, 3 ≤ n → ∀ v, fromTok v → σ n v = feat (tok n) v
  /-- the token's own code and its marker, which the first and the last layer take away -/
  code : ∀ n, 3 ≤ n → ∀ v, (132 ≤ v ∧ v < 153) ∨ v = 155 → σ n v = Chip.feat (tok n) v
  ff : ∀ n, 3 ≤ n → ∀ l, Eqns (σ n) (nodesOf l)
  state : ∀ n, 3 ≤ n → ∀ l j x, ∀ h : HD, (headsOf l)[j]? = some h → ∀ v : VH, h.vh[x]? = some v → S l j x n = stepSt σ n h.k v (S l j x (n - 1))
  made : ∀ n, 3 ≤ n → ∀ l v, madeBy l v → σ n v = partOut σ n (headsOf l) (fun j x => S l j x n) v
  rom : ∀ n, 3 ≤ n → ∀ b, b < 4 → σ n (562 + b) = σ n (2918 + b) + partOut σ n (headsOf 7) (fun j x => S 7 j x n) (562 + b)
  ram : ∀ n, 3 ≤ n → ∀ i, i < 32 → σ n (2689 + i) = σ n (2922 + i) + partOut σ n (headsOf 15) (fun j x => S 15 j x n) (2689 + i)

/-! ### the states that the host loads -/

/-- a row with the constant in its first two columns and the numbers `f` from column 2 on -/
def rowOf (f : ℕ → ℚ) (c : ℕ) : ℚ := if c < 2 then 16777216 else f (c - 2)
/-- `n` bits of a number as a row -/
def bitRow (n a c : ℕ) : ℚ := rowOf (fun i => if i < n then 128 * B (a.testBit i = true) else 0) c

/-- the first column of bit `i` in the register rows -/
def bitCol (i : ℕ) : ℕ := (regCols.findIdx fun p => Nat.beq p.1 i) + 2

/-- a row of a register: each bit in its first column -/
def regRow (w : Word) (c : ℕ) : ℚ :=
  rowOf (fun j => match regCols[j]? with
    | none => 0
    | some p => if j + 2 = bitCol p.1 then 128 * B (w.toNat.testBit p.1 = true) else 0) c

/-- the rows of a read-only table: word `base + 16 p + 8 half + k` stands in the pair of rows `p, p + 64`, byte `b` in column `2 + 32 half + 4 k + b` -/
def tableRow (words : ℕ → Word) (base r c : ℕ) : ℚ :=
  rowOf (fun j => if j < 64 ∧ j / 32 = r / 64 then (M.byte (words (base + 16 * (r % 64) + 8 * (j / 32) + j % 32 / 4)) (j % 4) : ℚ) else 0) c

/-- 64 bits: the eight bytes of the words `2 i` and `2 i + 1` -/
def twoWords (words : ℕ → Word) (i : ℕ) : ℕ := (words (2 * i)).toNat + 2 ^ 32 * (words (2 * i + 1)).toNat

/-! ### what the tables hold, as they are read -/

abbrev RCol := ℕ × Form × List ℤ
def rc0 : RCol := (0, [], [])
/-- column `2 + j` of a register row: the bit it belongs to, its form and its weights over the last four positions -/
def rc (j : ℕ) : RCol := regCols.getD j rc0
/-- the number of these columns -/
def rcN : ℕ := regCols.length

/-- the columns of bit `i` of row `r` together -/
def colSum (S : St) (r i : ℕ) : ℚ := ∑ j ∈ Finset.range rcN, if (rc j).1 = i then S r (2 + j) else 0

/-- the rows hold the registers `reg` -/
def RegRows (S : St) (reg : ℕ → Word) : Prop :=
  ∀ r, 1 ≤ r → r < 32 → S r 0 = 16777216 ∧ ∀ i, i < 32 → colSum S r i = 128 * B ((reg r).toNat.testBit i = true)

/-- the row holds the word `w`: it was never written and `w` is 0, or its constant is set and its two blocks add up to the bits of `w` -/
def RamRow (S : St) (r : ℕ) (w : Word) : Prop :=
  (S r 0 = 0 ∧ w = 0) ∨ (S r 0 = 16777216 ∧ ∀ i, i < 32 → S r (2 + i) + S r (34 + i) = 128 * B (w.toNat.testBit i = true))

/-- the word that key head `h`, value head `x`, row `r` holds -/
def ramIdx (h x r : ℕ) : ℕ := 4096 * (h / 16) + 32 * r + 16 * x + h % 16

/-- the row that holds digit `q` in `m / 4` copies -/
def quoRow (m q c : ℕ) : ℚ := rowOf (fun i => if i < m then 128 * B (q.testBit (i % 4) = true) else 0) c

/-- the tables hold the digits `g 0 … g 7` -/
def QuoRows (S : States) (n : ℕ) (g : ℕ → ℕ) : Prop := ∀ d, d < 8 → ∀ c, S 9 (3 + d / 2) (d % 2) n 0 c = quoRow (4 * (8 - d)) (g d) c

/-- a table of bits: a row is empty, or its two constants are set and every other entry is 0 or 128 -/
def Clean (S : St) : Prop := ∀ r, r < 128 → (∀ c, S r c = 0) ∨ (S r 0 = 16777216 ∧ S r 1 = 16777216 ∧ ∀ c, 2 ≤ c → S r c = 0 ∨ S r c = 128)

/-- the tables of bits: program counter, run flag and flag of an open tool call; registers; quotient digits; digit file; data memory; text buffer -/
def BitTable (l j x : ℕ) : Prop :=
  (l = 1 ∧ (j = 0 ∨ j = 4 ∨ j = 5) ∧ x = 0) ∨ (l = 9 ∧ (j < 3 ∧ x = 0 ∨ 3 ≤ j ∧ j < 7 ∧ x < 2)) ∨ (l = 11 ∧ j < 8 ∧ x < 2) ∨ ((l = 13 ∨ l = 15) ∧ j < 16 ∧ x < 2) ∨
    (l = 19 ∧ j = 0 ∧ x < 2)

/-- The states before the start token hold the machine state `s` and the memories `E`.  Registers and data memory are asked for as they are read: a bit may stand in any of its columns, a word
of the memory in either block, as earlier tokens have written it; the tables of the quotient may hold any digits, and the second row of the counter of instructions is empty behind a jump.
So the states that a run leaves behind are loaded states again.
The text buffer has 80 rows; its other words read 0.  The digit file holds any digits.  The flag of an open tool call holds any bit, and the counter of caught text any count up to 80, or their
rows were never written.  In the tables of bits every row is empty, or has its two constants and otherwise 0 and 128. -/
structure Loaded (E : M.Env) (s : M.State) (S : States) : Prop where
  arm : (∀ c, S 1 5 0 2 0 c = 0) ∨ ∃ a, ∀ c, S 1 5 0 2 0 c = bitRow 1 a c
  cap : (∀ c, S 3 0 0 2 0 c = 0) ∨ ∃ k, k ≤ 80 ∧ ∀ c, S 3 0 0 2 0 c = if c = 2 then 128 * (1 / 2) ^ k else 0
  dig : ∀ j, j < 8 → ∀ x, x < 2 → ∀ r, r < 128 → ∃ a, ∀ c, S 11 j x 2 r c = bitRow 4 a c
  text : ∀ x, x < 2 → ∀ r, 1 ≤ r → r ≤ 80 → (∀ c, S 19 0 x 2 r c = 0) ∧ twoWords E.text (2 * r + x) = 0 ∨
    ∀ c, S 19 0 x 2 r c = bitRow 64 (twoWords E.text (2 * r + x)) c
  text0 : ∀ i, i < 512 → (i < 4 ∨ 324 ≤ i) → E.text i = 0
  pc : ∀ c, S 1 0 0 2 0 c = bitRow 16 s.anchor c
  cnt0 : ∀ c, S 1 1 0 2 0 c = if c = 2 then 128 * (1 / 2) ^ s.n else 0
  cnt1 : (∀ c, S 1 1 0 2 1 c = if c < 2 then 16777216 else 0) ∨ ∀ c, S 1 1 0 2 1 c = 0
  rom : ∀ h, h < 32 → ∀ x, x < 2 → ∀ r, r < 128 → ∀ c,
    (if h < 16 then S 5 h x 2 r c else S 7 (h - 16) x 2 r c) = tableRow E.rom (2048 * h + 1024 * x) r c
  reg : ∀ p, p < 3 → RegRows (S 9 p 0 2) s.reg
  quo : ∃ g : ℕ → ℕ, (∀ d, g d < 16) ∧ QuoRows S 2 g
  drom : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → ∀ c, S 17 h x 2 r c = tableRow E.drom (2048 * h + 1024 * x) r c
  ram1 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x 2) r (s.ram (ramIdx h x r))
  ram2 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 15 h x 2) r (s.ram (ramIdx (16 + h) x r))
  clean : ∀ l j x, BitTable l j x → Clean (S l j x 2)

end Chip
