/-
Chip.ChatRun: the chat program that comes with the model, line by line.  The language model writes text; when it closes a tool call, the processor inside the model takes over, runs its program and prints; then the language
model goes on.  Every token goes through the eleven layers of the machine.  The next token is read from the 21 code columns behind these layers; only where they are 0 does the language model choose.

The code is `RvChat.generate` with `_chip_step`, `circuit_token` and `code_token` (chat.py), `decode_code` (core.py) and the table `printable` (bridge.py).  It runs the eleven layers either as the library's own modules
(option `--slow`) or with the stored zeros left out (the default); both are covered, because products that are 0 may stand in a sum or be left out (`Sum32.without_zeros`).
-/
import Chip.LibRun
import Chip.ChatZeros

open scoped BigOperators

namespace Chip

open M (Tok)

/-! ### the next token -/

/-- `printable[p]`: the text token that stands for the byte `p`, and for `p` from 256 to 259 one of four marks of the conversation -/
def charTok (p : ℕ) : ℕ :=
  if p < 33 then p + 188 else if p < 127 then p - 33 else if p < 161 then p + 94 else if p < 173 then p - 67 else if p = 173 then 255 else if p < 256 then p - 68 else p + 247810

/-- `sum(b << i for i, b in enumerate(bits))` with `bits = (code > 0)`: the signs of `n` columns from column `c` on, read as a number -/
def signs (y : Col) (c n : ℕ) : ℕ := ∑ i ∈ Finset.range n, if 0 < y (c + i) then 2 ^ i else 0

open Classical in
/-- The first lines of `code_token`: nothing where the 21 code columns are all 0 (`if not bool((code != 0).any()): return None`), otherwise the number of a family, from 5 signs, and a payload, from 16. -/
noncomputable def readCode (y : Col) : Option (ℕ × ℕ) := if ∀ i, i < 21 → y (194 + i) = 0 then none else some (signs y 194 5, signs y 199 16)

/-- `decode_code`, and the last line of `code_token`: the number of the token that a code names.  The families 0 to 11 have payloads, the families 12 to 19 are single tokens, and family 20 stands for the text tokens that the
machine prints.  Nothing where the code names no token; the program stops with an error there. -/
def codeTok (f p : ℕ) : Option ℕ :=
  if f < 12 then (if p < famSize f then some (248320 + famBase f + p) else none) else if f < 20 then some (248320 + famBase f) else if f = 20 then (if p < 260 then some (charTok p) else none) else none

/-- **The next token**, when the columns behind the eleven layers are `y` and the present token is number `i`.  If the code columns name a token, it is this one.  If they are all 0, the present token must be one of the text (at a
token of the machine the program stops with an error), and the next one is any token of the text: the one with the greatest score of the language model, `torch.argmax(logits[: self.v0])`, about which nothing is assumed. -/
def ChatNext (y : Col) (i j : ℕ) : Prop :=
  match readCode y with
  | some (f, p) => codeTok f p = some j
  | none => i < 248320 ∧ j < 248320

/-! ### the run -/

/-- **A run of the chat program**, as far as position `N`.  The positions 0 to 2 are the last three tokens of the prompt, and the states `T` at position 2 are those that the loader has written.  `ids n` is the number of the token at
position `n`, `x n l` the stream before part `l` of the eleven layers, `c` what the convolutions remember, `T l j w n` the states.  The loop of the program ends at the end of the conversation or at one of its two limits, for the
number of text tokens and for the number of machine tokens; started from the command line it also ends where the emulator that runs beside it expects another token.  `N` is the last position that was computed; the end mark of the
conversation, which the program still shows, comes behind it. -/
structure ChatRuns (L : Lib) (txt : ℕ → ℕ) (N : ℕ) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (T : States) : Prop where
  /-- `nxt = int(torch.argmax(logits[: self.v0]))`: the first token is one of the text, chosen by the language model -/
  first : ids 3 < 248320
  /-- `h = self.cm.embed_tokens(self.g_ids)`, then `h = self.cm.layers[L](h, ...)` for the eleven layers: every token, of the text or of the machine.  In the 2,560 original columns stand some numbers `o l k`: at a word of the language model
  the word's own numbers, which the eleven layers do not change, and at a token of the machine 0.  Only the norms see them, and all that is asked is that none is larger than `2 ^ 16` in size; those of the published file are much smaller -/
  layers : ∀ n, 3 ≤ n → n ≤ N → ∃ o : ℕ → ℕ → ℚ, (∀ l k, |o l k| ≤ 2 ^ 16) ∧ LibAt L (rowCol txt (ids n)) o x c T n
  /-- `nxt = self.circuit_token(hc)`, and behind a token of the text `nxt = ct if ct is not None else int(torch.argmax(logits[: self.v0]))` -/
  next : ∀ n, 3 ≤ n → n < N → ChatNext (x n 23) (ids n) (ids (n + 1))

/-- **The run computes with the whole vocabulary**: `own i k` is the number that the vocabulary row of the token `i` has in the original column `k`, and at every position from 3 on the original columns hold, before every part, the row of the
token that stands there.  `ChatRuns` says less about these columns; so this is asked for where a run is to be shown that is the one of a given file. -/
def WithVocabulary (L : Lib) (txt : ℕ → ℕ) (own : ℕ → ℕ → ℚ) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (T : States) : Prop :=
  ∀ n, 3 ≤ n → LibAt L (rowCol txt (ids n)) (fun _ => own (ids n)) x c T n

theorem WithVocabulary.layers {L : Lib} {txt : ℕ → ℕ} {own : ℕ → ℕ → ℚ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {T : States} (V : WithVocabulary L txt own ids x c T) (small : ∀ i k, |own i k| ≤ 2 ^ 16) (n : ℕ) (hn : 3 ≤ n) :
    ∃ o : ℕ → ℕ → ℚ, (∀ l k, |o l k| ≤ 2 ^ 16) ∧ LibAt L (rowCol txt (ids n)) o x c T n := ⟨_, fun _ k => small (ids n) k, V n hn⟩

/-- every position follows the rules of the main proof -/
theorem ChatRuns.rule {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {T : States} (R : ChatRuns L txt N ids x c T) (n : ℕ) (h1 : 3 ≤ n) (h2 : n ≤ N) : FAt L.arith (rowCol txt (ids n)) x c T n := by
  obtain ⟨o, ho, h⟩ := R.layers n h1 h2
  exact h.rule ho

/-! ### reading a code -/

/-- the code columns hold the code of family `f` and payload `p`: one of the two numbers `2 ^ -20` and `-2 ^ -20` for each bit -/
def Codes (y : Col) (f p : ℕ) : Prop := ∀ i, i < 21 → y (194 + i) = (2 * B (codeBit f p i = true) - 1) / 2 ^ 20

theorem Codes.pos {y : Col} {f p : ℕ} (h : Codes y f p) {i : ℕ} (hi : i < 21) : 0 < y (194 + i) ↔ codeBit f p i = true := by
  rw [h i hi]
  cases codeBit f p i <;> norm_num [B]

/-- the bits of a number below `2 ^ n`, added up again -/
theorem sum_bits (x n : ℕ) (hx : x < 2 ^ n) : (∑ i ∈ Finset.range n, if x.testBit i = true then 2 ^ i else 0) = x := by
  have key : ∀ m, (∑ i ∈ Finset.range m, if x.testBit i = true then 2 ^ i else 0) = x % 2 ^ m := by
    intro m
    induction m with
    | zero => simp [Nat.mod_one]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.mod_lt (x / 2 ^ m) (show 0 < 2 by norm_num)
      rcases (by omega : x / 2 ^ m % 2 = 0 ∨ x / 2 ^ m % 2 = 1) with h | h <;> simp [h]
  rw [key, Nat.mod_eq_of_lt hx]

/-- **The program reads from the code columns what the last layer has written.** -/
theorem Codes.read {y : Col} {f p : ℕ} (h : Codes y f p) (hf : f < 32) (hp : p < 65536) : readCode y = some (f, p) := by
  unfold readCode
  rw [ite_eq_right fun z => by
    have a := h 0 (by norm_num)
    rw [z 0 (by norm_num)] at a
    cases e : codeBit f p 0 <;> rw [e] at a <;> norm_num [B] at a]
  have a : signs y 194 5 = f := by
    rw [← sum_bits f 5 (by norm_num; exact hf)]
    unfold signs
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have := h.pos (i := i) (by omega)
    unfold codeBit at this
    rw [ite_eq_left hi] at this
    simp only [this]
  have b : signs y 199 16 = p := by
    rw [← sum_bits p 16 (by norm_num; exact hp)]
    unfold signs
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have := h.pos (i := i + 5) (by omega)
    unfold codeBit at this
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, show 194 + (i + 5) = 199 + i by omega] at this
    simp only [this]
  rw [a, b]

theorem codeTok_known {t : Tok} (h : Known t) : codeTok t.fam t.pay = some (idOf t) := by
  obtain ⟨f, p⟩ := t
  obtain ⟨h1, h2⟩ := h
  have h1 : f < 20 := h1
  have h2 : p < famSize f := h2
  show codeTok f p = some (248320 + (famBase f + p))
  unfold codeTok
  by_cases c : f < 12
  · rw [ite_eq_left c, ite_eq_left h2, Nat.add_assoc]
  · have one : ∀ f, f < 20 → 12 ≤ f → famSize f = 1 := by decide
    rw [one f h1 (by omega)] at h2
    rw [ite_eq_right c, ite_eq_left h1, show p = 0 by omega, Nat.add_zero]

/-- the code of a machine token: the program goes on with this token … -/
theorem ChatNext.machine {y : Col} {t : Tok} (h : Codes y t.fam t.pay) (k : Known t) {i j : ℕ} (hn : ChatNext y i j) : j = idOf t := by
  unfold ChatNext at hn
  rw [h.read (lt_trans k.1 (by norm_num)) (known_pay k)] at hn
  have hn : codeTok t.fam t.pay = some j := hn
  rw [codeTok_known k, Option.some.injEq] at hn
  exact hn.symm

/-- … the code of a printed character: with the text token that stands for it … -/
theorem ChatNext.char {y : Col} {p : ℕ} (h : Codes y 20 p) (hp : p < 260) {i j : ℕ} (hn : ChatNext y i j) : j = charTok p := by
  unfold ChatNext at hn
  rw [h.read (by norm_num) (by omega)] at hn
  have hn : codeTok 20 p = some j := hn
  unfold codeTok at hn
  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_left hp, Option.some.injEq] at hn
  exact hn.symm

/-- … and no code at all: the language model chooses -/
theorem ChatNext.silent {y : Col} (h : ∀ i, i < 21 → y (194 + i) = 0) {i j : ℕ} (hn : ChatNext y i j) : i < 248320 ∧ j < 248320 := by
  unfold ChatNext readCode at hn
  rw [ite_eq_left h] at hn
  exact hn

/-- the row of a text token that the machine can print carries the code of its character: `echo` in Chip.Rows is the same table, read in the other direction -/
theorem echo_charTok {p : ℕ} (hp : p < 260) : echo (charTok p) = some p ∧ charTok p < 248320 ∧ charTok p ≠ 248058 ∧ charTok p ≠ 248059 := by
  unfold charTok
  split_ifs with h1 h2 h3 h4 h5 h6 <;> refine ⟨?_, by omega, by omega, by omega⟩ <;> unfold echo <;> repeat' split_ifs
  all_goals first | (rw [Option.some.injEq]; omega) | omega

theorem Spells.codes {y : Col} {t : Tok} (h : Spells y t) : Codes y t.fam t.pay := h.code

end Chip
