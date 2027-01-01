/-
ChatSum: a program that adds, in the chat.  Here the answer itself is proven, as far as the text that the user reads: behind every closed tool call stands the sum of the numbers in the call, or "error" if the call holds no plain sum.
-/
import ChatTotal
import Adder.Run

namespace Chip

open M (Word Tok)
open Link (OState)
open Adder (Mem chars)
open Sha (adr adr_toNat adr_add word_adr)

/-- what the program answers to the text `T` in the buffer -/
def sumAnswer (T : ℕ → Word) : List ℕ := Adder.answer (chars T)

/-- the host has written the text of the call -/
theorem mem_textIn {σ : Step32.State} (h : Adder.Code σ.mem) (T : ℕ → Word) : Mem T (textIn T σ).mem := by
  have out : ∀ a : ℕ, a < 2 ^ 32 → (a < 32768 ∨ 34816 ≤ a) → (textIn T σ).mem (adr a) = σ.mem (adr a) := fun a h1 h2 => by
    show (if 32768 ≤ (adr a).toNat ∧ (adr a).toNat < 34816 then _ else _) = _
    rw [adr_toNat h1, ite_eq_right (by omega)]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [← h i hi]; show Sha.word _ (adr (0x40000 + 4 * i)) = Sha.word _ (adr (0x40000 + 4 * i))
    rw [word_adr, word_adr, out _ (by omega) (by omega), out _ (by omega) (by omega), out _ (by omega) (by omega), out _ (by omega) (by omega)]
  · have b : ∀ j, j < 4 → (textIn T σ).mem (adr (0x8000 + 4 * i + j)) = (T i).extractLsb' (8 * j) 8 := fun j hj => by
      show (if 32768 ≤ (adr _).toNat ∧ (adr _).toNat < 34816 then _ else _) = _
      rw [adr_toNat (by omega), ite_eq_left (by omega), show (0x8000 + 4 * i + j - 32768) / 4 = i by omega, show (0x8000 + 4 * i + j - 32768) % 4 = j by omega]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, show (256 : ℕ) ^ j = 2 ^ (8 * j) by rw [pow_mul]; norm_num]
    have b0 := b 0 (by norm_num)
    rw [Nat.add_zero] at b0
    rw [word_adr, b 3 (by norm_num), b 2 (by norm_num), b 1 (by norm_num), b0]
    exact Sha.word_bytes (T i)

/-- **The program answers as it should.** -/
theorem sum_priced : Priced Adder.Waiting Adder.Place sumAnswer Adder.budget where
  begins T σ h := by
    obtain ⟨ρ, m, rfl, hc⟩ := h
    exact Adder.begins (mem_textIn (σ := ⟨ρ, Sha.at' 2, m⟩) hc T)
  goes T p r σ h := h.follows
/-- the rows 1 to 80 have 1,280 bytes, so there is one bound for all texts -/
theorem sum_top (T : ℕ → Word) : Adder.budget T ≤ 161733 := by
  have : (chars T).length ≤ 1280 := (Adder.seen_le _).trans (by rw [Adder.words_length])
  unfold Adder.budget; omega
theorem sum_answers : Answers Adder.Waiting Adder.Place sumAnswer 161733 := sum_priced.answers sum_top

/-! ### the characters of a call -/

/-- **The characters of a token**: its first 16 bytes, as far as they are not 0.  `txt q` gives them as one number, the first byte lowest. -/
def tokenChars (txt : ℕ → ℕ) (q : ℕ) : List ℕ := ((List.range 16).map fun j => txt q / 256 ^ j % 256).filter (· ≠ 0)

/-- the characters in the rows 1 to `n` of the buffer -/
def rowChars (row : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).flatMap fun r => ((List.range 16).map fun j => row (r + 1) / 256 ^ j % 256).filter (· ≠ 0)

theorem rows_words (c : Caught) (T : ℕ → Word) (hT : T = c.text) : ∀ n, n ≤ 80 → Adder.seen (Adder.words T (4 * n)) = (List.range' (80 - n) n).flatMap fun r => ((List.range 16).map fun j => c.row (r + 1) / 256 ^ j % 256).filter (· ≠ 0) := by
  have four : ∀ i, (T i).toNat = c.row (i / 4) / 2 ^ (32 * (i % 4)) % 2 ^ 32 := fun i => by rw [hT]; unfold Caught.text; rw [BitVec.toNat_ofNat]
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have step : ∀ k, k + 1 ≤ 320 → Adder.words T (k + 1) = Adder.bytes (T (324 - (k + 1))).toNat ++ Adder.words T k := fun k _ => rfl
    have b : ∀ k, k < 4 → Adder.bytes (T (4 * (80 - n) + k)).toNat = (List.range 4).map fun j => c.row (80 - n) / 256 ^ (4 * k + j) % 256 := fun k hk => by
      rw [four, show (4 * (80 - n) + k) / 4 = 80 - n by omega, show (4 * (80 - n) + k) % 4 = k by omega]
      generalize c.row (80 - n) = y
      have e : (2 : ℕ) ^ (32 * k) = 256 ^ (4 * k) := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; congr 1; ring
      unfold Adder.bytes
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, pow_add, ← Nat.div_div_eq_div_mul, e]
      generalize y / 256 ^ (4 * k) = z
      norm_num
      omega
    rw [show 4 * (n + 1) = 4 * n + 3 + 1 by ring, step _ (by omega), show 4 * n + 3 = 4 * n + 2 + 1 by ring, step _ (by omega), show 4 * n + 2 = 4 * n + 1 + 1 by ring, step _ (by omega), show 4 * n + 1 = 4 * n + 0 + 1 by ring, step _ (by omega), Nat.add_zero,
      show 324 - (4 * n + 2 + 1 + 1) = 4 * (80 - n) + 0 by omega, show 324 - (4 * n + 1 + 1 + 1) = 4 * (80 - n) + 1 by omega, show 324 - (4 * n + 0 + 1 + 1) = 4 * (80 - n) + 2 by omega, show 324 - (4 * n + 1) = 4 * (80 - n) + 3 by omega,
      b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num)]
    unfold Adder.seen at ih ⊢
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append, ih (by omega), List.range'_succ, List.flatMap_cons, show 80 - (n + 1) + 1 = 80 - n by omega]
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.filter_append, ← List.filter_append, ← List.filter_append]
    rfl

/-- what the program sees of a call: the characters of its rows -/
theorem chars_rows (c : Caught) : chars c.text = rowChars c.row 80 := by
  unfold chars rowChars
  have := rows_words c c.text rfl 80 le_rfl
  rw [show 4 * 80 = 320 from rfl] at this
  rw [this, List.range_eq_range' (n := 80)]

/-- the caught rows of a call with the tokens `qs` -/
theorem caught_call (txt : ℕ → ℕ) (c0 : Caught) (u : List ℕ) : ∀ qs : List ℕ, (∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) → qs.length ≤ 80 →
    (caughtAfter txt c0 (u ++ [qOpen] ++ qs)).on = true ∧ (caughtAfter txt c0 (u ++ [qOpen] ++ qs)).count = qs.length ∧
      ∀ r, (caughtAfter txt c0 (u ++ [qOpen] ++ qs)).row (r + 1) = if r < qs.length then txt (qs.getD r 0) % 2 ^ 128 else 0 := by
  intro qs
  induction qs using List.reverseRecOn with
  | nil =>
    intro _ _
    rw [List.append_nil, caughtAfter_snoc]
    unfold Caught.add; rw [ite_eq_left rfl]
    exact ⟨rfl, rfl, fun r => rfl⟩
  | append_singleton qs q ih =>
    intro h len
    rw [List.length_append, List.length_singleton] at len
    obtain ⟨a, b, d⟩ := ih (fun x hx => h x (List.mem_append_left _ hx)) (by omega)
    obtain ⟨n1, n2⟩ := h q (by simp)
    rw [← List.append_assoc, caughtAfter_snoc]
    unfold Caught.add; rw [ite_eq_right n1, ite_eq_right n2, ite_eq_left a]
    refine ⟨rfl, by show _ + 1 = _; rw [b, List.length_append, List.length_singleton], fun r => ?_⟩
    show (if r + 1 = min (_ + 1) 80 then txt q % 2 ^ 128 else _) = _
    rw [b, show min (qs.length + 1) 80 = qs.length + 1 by omega, List.length_append, List.length_singleton]
    by_cases e : r = qs.length
    · subst e
      rw [ite_eq_left rfl, ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp
    · rw [ite_eq_right (by omega), d]
      by_cases lt : r < qs.length
      · rw [ite_eq_left lt, ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left lt]
      · rw [ite_eq_right lt, ite_eq_right (by omega)]

theorem low_byte (x : ℕ) {j : ℕ} (hj : j < 16) : x % 2 ^ 128 / 256 ^ j % 256 = x / 256 ^ j % 256 := by
  have e : (2 : ℕ) ^ 128 = 256 ^ j * (256 * 256 ^ (15 - j)) := by
    rw [← pow_succ', ← pow_add, show j + (15 - j + 1) = 16 by omega]; norm_num
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- **What the program sees of a call are the characters of its tokens**, however the text is cut into tokens. -/
theorem chars_call (txt : ℕ → ℕ) (c0 : Caught) (u qs : List ℕ) (h : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) (short : qs.length ≤ 80) :
    chars ((caughtAfter txt c0 (u ++ [qOpen] ++ qs)).add txt qClose).text = qs.flatMap (tokenChars txt) := by
  obtain ⟨_, _, d⟩ := caught_call txt c0 u qs h short
  have row : ((caughtAfter txt c0 (u ++ [qOpen] ++ qs)).add txt qClose).row = (caughtAfter txt c0 (u ++ [qOpen] ++ qs)).row := by
    unfold Caught.add; rw [ite_eq_right (by decide), ite_eq_left rfl]
  rw [chars_rows, row]
  unfold rowChars
  have one : ∀ r, (((List.range 16).map fun j => (caughtAfter txt c0 (u ++ [qOpen] ++ qs)).row (r + 1) / 256 ^ j % 256).filter (· ≠ 0)) = if r < qs.length then tokenChars txt (qs.getD r 0) else [] := fun r => by
    rw [d]
    by_cases lt : r < qs.length
    · rw [ite_eq_left lt, ite_eq_left lt]; unfold tokenChars
      congr 1
      exact List.map_congr_left fun j hj => low_byte _ (List.mem_range.mp hj)
    · rw [ite_eq_right lt, ite_eq_right lt]; simp
  have all : ∀ (l : List ℕ) (n : ℕ), l.length ≤ n → ((List.range n).flatMap fun r => if r < l.length then tokenChars txt (l.getD r 0) else []) = l.flatMap (tokenChars txt) := by
    intro l
    induction l with
    | nil => intro n _; simp
    | cons q l ih =>
      intro n hn
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by rw [List.length_cons] at hn; omega⟩
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons, ← ih n (by rw [List.length_cons] at hn; omega)]
      simp
  rw [List.flatMap_congr fun r _ => one r]
  exact all qs 80 short

/-! ### the answer, character by character -/

theorem answer_small (t : List ℕ) : ∀ p ∈ Adder.answer t, p < 260 := by
  have a : ∀ p ∈ [10, 256, 10], p < 260 := by decide
  have b : ∀ p ∈ [10, 257, 10, 258, 10, 10, 259, 10], p < 260 := by decide
  have d : ∀ p ∈ Adder.error, p < 260 := by decide
  have fr : ∀ l : List ℕ, (∀ p ∈ l, p < 260) → ∀ p ∈ Adder.frame l, p < 260 := fun l h p hp => by
    unfold Adder.frame at hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact a p hp
      · exact h p hp
    · exact b p hp
  refine fr _ fun p hp => ?_
  cases e : (Adder.expression t).bind Adder.total with
  | none => rw [e] at hp; exact d p hp
  | some v =>
    rw [e] at hp
    have hp : p ∈ Adder.decimal v := hp
    unfold Adder.decimal at hp
    split_ifs at hp
    · simp at hp; omega
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      have := Nat.digits_lt_base (by norm_num : 1 < 10) (List.mem_reverse.mp hd)
      omega

/-- what the user reads behind a closed call whose tokens make the text `t`: the answer in its frame, and the new line that ends the run -/
def replyTo (t : List ℕ) : List ℕ := (Adder.answer t).map charTok ++ [charTok 10]

theorem reply_free (t : List ℕ) : qOpen ∉ replyTo t ∧ qClose ∉ replyTo t := by
  have key : ∀ q ∈ replyTo t, ∃ p, p < 260 ∧ q = charTok p := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact ⟨p, answer_small t p hp, rfl⟩
    · exact ⟨10, by norm_num, List.mem_singleton.mp hq⟩
  constructor <;> intro h <;> obtain ⟨p, hp, e⟩ := key _ h
  · exact (echo_charTok hp).2.2.1 e.symm
  · exact (echo_charTok hp).2.2.2 e.symm

/-! ### where a call stands in the text -/

/-- the text of the chat with this program -/
abbrev sumText (txt : ℕ → ℕ) (c : Caught) (u : List ℕ) : List ℕ := chatText txt sumAnswer c u

theorem sumText_cons (txt : ℕ → ℕ) (c : Caught) (q : ℕ) (u : List ℕ) : sumText txt c (q :: u) = (if q = qClose then qClose :: replyTo (chars (c.add txt qClose).text) else [q]) ++ sumText txt (c.add txt q) u := rfl

theorem past {q : ℕ} : ∀ {a x r b : List ℕ}, x ++ q :: r = a ++ b → q ∉ a → ∃ x', x = a ++ x' ∧ x' ++ q :: r = b
  | [], x, _, _, h, _ => ⟨x, rfl, h⟩
  | y :: a, [], r, b, h, n => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by rw [h.1]; simp) n
  | y :: a, z :: x, r, b, h, n => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨x', e1, e2⟩ := past h.2 fun c => n (List.mem_cons_of_mem _ c)
    exact ⟨x', by rw [h.1, e1]; rfl, e2⟩

/-- a closing token in the text is a word of the language model, and behind it stands the reply -/
theorem split_close (txt : ℕ → ℕ) : ∀ (u : List ℕ) (c : Caught) (x r : List ℕ), sumText txt c u = x ++ qClose :: r →
    ∃ u1 u2, u = u1 ++ qClose :: u2 ∧ x = sumText txt c u1 ∧ r = replyTo (chars ((caughtAfter txt c u1).add txt qClose).text) ++ sumText txt ((caughtAfter txt c u1).add txt qClose) u2 := by
  intro u
  induction u with
  | nil => intro c x r h; simp [sumText, chatText] at h
  | cons q u ih =>
    intro c x r h
    rw [sumText_cons] at h
    by_cases e : q = qClose
    · subst e
      rw [ite_eq_left rfl] at h
      cases x with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at h
        exact ⟨[], u, rfl, rfl, h.symm⟩
      | cons y x =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨x', e1, e2⟩ := past h.2.symm (reply_free _).2
        obtain ⟨u1, u2, rfl, e3, e4⟩ := ih _ x' r e2.symm
        refine ⟨qClose :: u1, u2, rfl, ?_, e4⟩
        rw [sumText_cons, ite_eq_left rfl, ← h.1, e1, e3]; rfl
    · rw [ite_eq_right e] at h
      cases x with
      | nil => simp only [List.cons_append, List.nil_append, List.cons.injEq] at h; exact absurd h.1 e
      | cons y x =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨u1, u2, rfl, e3, e4⟩ := ih _ x r h.2
        refine ⟨q :: u1, u2, rfl, ?_, e4⟩
        rw [sumText_cons, ite_eq_right e, ← h.1, e3]; rfl

/-- a text without a closing token is made of words of the language model only -/
theorem only_words (txt : ℕ → ℕ) : ∀ (u : List ℕ) (c : Caught), qClose ∉ sumText txt c u → sumText txt c u = u := by
  intro u
  induction u with
  | nil => intro _ _; rfl
  | cons q u ih =>
    intro c h
    rw [sumText_cons] at h ⊢
    have e : q ≠ qClose := fun e => h (by rw [ite_eq_left e]; simp)
    rw [ite_eq_right e] at h ⊢
    rw [ih _ fun k => h (List.mem_append_right _ k)]; rfl

/-- an opening token is a word of the language model, and so is what stands behind it up to the closing token -/
theorem split_open (txt : ℕ → ℕ) : ∀ (u : List ℕ) (c : Caught) (v qs : List ℕ), sumText txt c u = v ++ qOpen :: qs → qClose ∉ qs → ∃ u0, u = u0 ++ qOpen :: qs := by
  intro u
  induction u with
  | nil => intro c v qs h _; simp [sumText, chatText] at h
  | cons q u ih =>
    intro c v qs h n
    rw [sumText_cons] at h
    by_cases e : q = qClose
    · subst e
      rw [ite_eq_left rfl] at h
      cases v with
      | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at h; exact absurd h.1 (by decide)
      | cons y v =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨v', e1, e2⟩ := past h.2.symm (reply_free _).1
        obtain ⟨u0, rfl⟩ := ih _ v' qs e2.symm n
        exact ⟨qClose :: u0, rfl⟩
    · rw [ite_eq_right e] at h
      cases v with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        have := only_words txt u _ (by rw [h.2]; exact n)
        exact ⟨[], by rw [h.1, ← h.2, this]; rfl⟩
      | cons y v =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨u0, rfl⟩ := ih _ v qs h.2 n
        exact ⟨q :: u0, rfl⟩

/-- **Behind a call stands its answer.**  If the text of a chat is that of `Answers.chat`, and a call with the tokens `qs` stands in it, then the whole reply to it stands behind it; or, as far as the text goes, its beginning. -/
theorem behind_call {txt : ℕ → ℕ} {c0 : Caught} {t u v qs rest : List ℕ} {P : List ℕ → Prop}
    (h : t = sumText txt c0 u ∨ ∃ T, T = ((caughtAfter txt c0 u).add txt qClose).text ∧ sumText txt c0 u ++ [qClose] <+: t ∧ t <+: sumText txt c0 (u ++ [qClose]) ∧ P (chars T))
    (ht : t = v ++ [qOpen] ++ qs ++ [qClose] ++ rest) (free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) (short : qs.length ≤ 80) : replyTo (qs.flatMap (tokenChars txt)) <+: rest ∨ (rest <+: replyTo (qs.flatMap (tokenChars txt)) ∧ P (qs.flatMap (tokenChars txt))) := by
  have nc : qClose ∉ qs := fun h => (free _ h).2 rfl
  -- the words before the closing token
  have same : ∀ (u1 : List ℕ), v ++ [qOpen] ++ qs = sumText txt c0 u1 → chars ((caughtAfter txt c0 u1).add txt qClose).text = qs.flatMap (tokenChars txt) := fun u1 e => by
    obtain ⟨u0, rfl⟩ := split_open txt u1 c0 v qs (by rw [← e]; simp) nc
    rw [show u0 ++ qOpen :: qs = u0 ++ [qOpen] ++ qs by simp, chars_call txt c0 u0 qs free short]
  have key : ∀ (u1 : List ℕ), v ++ [qOpen] ++ qs = sumText txt c0 u1 → replyTo (chars ((caughtAfter txt c0 u1).add txt qClose).text) = replyTo (qs.flatMap (tokenChars txt)) := fun u1 e => congrArg replyTo (same u1 e)
  rcases h with h | ⟨T, rfl, h1, ⟨m, h2⟩, hP⟩
  · rw [ht] at h
    obtain ⟨u1, u2, _, e1, e2⟩ := split_close txt u c0 (v ++ [qOpen] ++ qs) rest (by rw [← h]; simp)
    rw [key u1 e1] at e2
    exact Or.inl ⟨_, e2.symm⟩
  · rw [ht] at h1 h2
    obtain ⟨u1, u2, e0, e1, e2⟩ := split_close txt (u ++ [qClose]) c0 (v ++ [qOpen] ++ qs) (rest ++ m) (by rw [← h2]; simp)
    rw [key u1 e1] at e2
    rcases List.eq_nil_or_concat u2 with rfl | ⟨u3, q, rfl⟩
    · obtain ⟨rfl, _⟩ := List.append_inj' e0 rfl
      refine Or.inr ⟨⟨m, ?_⟩, by rw [← same u e1]; exact hP⟩
      rw [e2]; simp [sumText, chatText]
    · -- a later call: the answer to this one is complete
      have e0 : u ++ [qClose] = (u1 ++ qClose :: u3) ++ [q] := by rw [e0]; simp
      obtain ⟨rfl, _⟩ := List.append_inj' e0 rfl
      left
      have big : sumText txt c0 (u1 ++ qClose :: u3) = sumText txt c0 u1 ++ qClose :: (replyTo (qs.flatMap (tokenChars txt)) ++ sumText txt ((caughtAfter txt c0 u1).add txt qClose) u3) := by
        rw [show u1 ++ qClose :: u3 = u1 ++ ([qClose] ++ u3) by simp]
        unfold sumText
        rw [chatText_append, ← key u1 e1]; rfl
      rw [big, ← e1] at h1
      obtain ⟨z, hz⟩ := h1
      refine ⟨sumText txt ((caughtAfter txt c0 u1).add txt qClose) u3 ++ [qClose] ++ z, ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hz ⊢
      have h3 := List.append_cancel_left hz
      simp only [List.cons.injEq, true_and] at h3
      have h4 := List.append_cancel_left h3
      simp only [List.cons.injEq, true_and] at h4
      exact h4

/-! ### the closing theorems -/

theorem sum_plain : plainWords Adder.program = true := by decide +kernel
theorem sum_length : Adder.program.length = 107 := by decide +kernel

/-- where the official model waits with the program in its code memory, so does the plain state -/
theorem sum_waits {E : M.Env} {s0 : M.State} {o0 : OState} (start : Shows E s0 o0) (waits : pcOf o0 = codeAddr 2) (code : HoldsCode Adder.program o0) : Link.Rel (plainOf o0) o0 ∧ Adder.Waiting (plainOf o0) := by
  have R0 := start.mid.1
  exact ⟨R0, (plainOf o0).reg, (plainOf o0).mem, by show plainOf o0 = ⟨_, codeAddr 2, _⟩; rw [← waits]; rfl, fun i hi => code.load R0 (by omega)⟩

/-- **The program that adds, in any run of the chat program.**

*Given:* a run of the chat program as a library computes it, with tokens `ids` at the positions 3 to `N`.  Its states at the beginning hold the 107 words of `Adder.program`, and the program waits behind its first call; registers and data are
arbitrary.  The first token of the language model does not close a tool call.  In the text that the user reads, a tool call with the tokens `qs`, at most 80, stands behind some text `v`.

*Then* the reply to it stands behind it (`replyTo`): in its frame the sum, if the expression of the call is a plain sum, and "error" if not, and a new line.  Or the run is just going: then the text has the beginning
of the reply, and since the closing token of the call the processor has written at most `3100 + 126 n` tokens.  Here `n` is the number of characters that the processor keeps of the call: of each token its first 16 bytes, as far as they
are not 0 (`tokenChars`).  So the whole reply stands there after at most so many tokens; for 300 characters these are 40,900.

The bound of 80 tokens is needed here, because the text buffer has 80 rows.  Of a longer call the processor keeps the first 79 tokens and the last one; the program would answer to these, and not to the call as it was written. -/
theorem sum_serves {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught} (loaded : ChatStarts E s0 c0 F)
    (shut : c0.on = false) (h3 : 3 ≤ N) {o0 : OState} (start : Shows E s0 o0) (waits : pcOf o0 = codeAddr 2) (code : HoldsCode Adder.program o0)
    {v qs rest : List ℕ} (text : visible ids N = v ++ [qOpen] ++ qs ++ [qClose] ++ rest) (free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) (short : qs.length ≤ 80) :
    replyTo (qs.flatMap (tokenChars txt)) <+: rest ∨ (rest <+: replyTo (qs.flatMap (tokenChars txt)) ∧
      sinceCall ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 3100 + 126 * (qs.flatMap (tokenChars txt)).length) := by
  obtain ⟨R0, w⟩ := sum_waits start waits code
  obtain ⟨u, h⟩ := sum_priced.chat run open3 loaded shut h3 start (by rw [waits]; decide) (code.plain R0 sum_plain) (code.last R0 (by rw [sum_length]; norm_num)) R0 w sum_top
  refine behind_call (P := fun l => sinceCall ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 3100 + 126 * l.length) (h.imp id fun ⟨T, e, a, b, d⟩ => ⟨T, e, a, b, ?_⟩) text free short
  unfold Adder.budget at d; omega

/-- **Below the limit of the chat program.**  The chat program stops an answer in which the processor has written 60,000 tokens, those of all its calls together.  If the processor keeps at most 450 characters of a call, the whole reply to this
call stands there after at most 59,800 tokens, counted from its closing token. -/
theorem sum_total {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught} (loaded : ChatStarts E s0 c0 F)
    (shut : c0.on = false) (h3 : 3 ≤ N) {o0 : OState} (start : Shows E s0 o0) (waits : pcOf o0 = codeAddr 2) (code : HoldsCode Adder.program o0)
    {v qs rest : List ℕ} (text : visible ids N = v ++ [qOpen] ++ qs ++ [qClose] ++ rest) (free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) (short : qs.length ≤ 80) (few : (qs.flatMap (tokenChars txt)).length ≤ 450) :
    replyTo (qs.flatMap (tokenChars txt)) <+: rest ∨ (rest <+: replyTo (qs.flatMap (tokenChars txt)) ∧ sinceCall ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 59800) :=
  (sum_serves run open3 loaded shut h3 start waits code text free short).imp id fun ⟨a, b⟩ => ⟨a, by omega⟩

/-- **No fault**: in such a run none stands among the tokens. -/
theorem sum_no_fault {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught} (loaded : ChatStarts E s0 c0 F)
    (shut : c0.on = false) (h3 : 3 ≤ N) {o0 : OState} (start : Shows E s0 o0) (waits : pcOf o0 = codeAddr 2) (code : HoldsCode Adder.program o0) : ∀ n, 3 ≤ n → n ≤ N → ¬FaultTok (ids n) := by
  obtain ⟨R0, w⟩ := sum_waits start waits code
  exact sum_answers.no_fault run open3 loaded shut h3 start (by rw [waits]; decide) (code.plain R0 sum_plain) (code.last R0 (by rw [sum_length]; norm_num)) R0 w

/-- **For every library, every vocabulary (`own`: its numbers in the original columns) and everything that the language model wants to say** there is such a chat, and no condition is left but that its first word does not close a tool call.
The chat program runs with the program in its states, the language model says its words wherever it is its turn, and behind every tool call of at most 80 tokens the user reads the reply. -/
theorem sum_chat (L : Lib) (txt say : ℕ → ℕ) (own : ℕ → ℕ → ℚ) (small : ∀ i k, |own i k| ≤ 2 ^ 16) (hsay : ∀ n, say n < 248320) (say3 : say 3 ≠ qClose) :
    ∃ (o0 : OState) (E : M.Env) (s0 : M.State) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (F : States), (Shows E s0 o0 ∧ pcOf o0 = codeAddr 2 ∧ HoldsCode Adder.program o0) ∧ ChatStarts E s0 Caught.nothing F ∧ ids 3 = say 3 ∧ WithVocabulary L txt own ids x c F ∧ ∀ N, 3 ≤ N →
      ChatRuns L txt N ids x c F ∧ (∀ n, 3 ≤ n → n < N → Quiet (x n 23) → ids (n + 1) = say (n + 1)) ∧
      ∀ v qs rest : List ℕ, visible ids N = v ++ [qOpen] ++ qs ++ [qClose] ++ rest → (∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) → qs.length ≤ 80 →
        replyTo (qs.flatMap (tokenChars txt)) <+: rest ∨ (rest <+: replyTo (qs.flatMap (tokenChars txt)) ∧
          sinceCall ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 3100 + 126 * (qs.flatMap (tokenChars txt)).length) := by
  have w : Adder.Waiting (startState Adder.program 2) := ⟨_, _, rfl, fun i hi => startState_load Adder.program 2 (by omega)⟩
  obtain ⟨o0, E, s0, ids, x, c, F, ⟨sh, pc, code, _⟩, St, first, V, K⟩ := sum_answers.exists sum_plain (by rw [sum_length]; norm_num) (by norm_num) w L txt say own small hsay say3
  refine ⟨o0, E, s0, ids, x, c, F, ⟨sh, pc, code⟩, St, first, V, fun N h3 => ?_⟩
  obtain ⟨R, words, _⟩ := K N h3
  exact ⟨R, words, fun v qs rest text free short => sum_serves R (by rw [first]; exact say3) St rfl h3 sh pc code text free short⟩

/-- **Two numbers.**  Behind a call with the expression `a+b` or `a + b`, in the form that the chat asks for, the user reads the decimal digits of the sum, in the frame of the answer. -/
theorem reply_two (a b : ℕ) {plus t : List ℕ} (h : plus = Adder.codes "+" ∨ plus = Adder.codes " + ")
    (ht : t = Adder.codes "\n<function=calc>\n<parameter=expression>\n" ++ Adder.decimal a ++ plus ++ Adder.decimal b ++ Adder.codes "\n</parameter>\n</function>\n") :
    replyTo t = (Adder.frame (Adder.decimal (a + b))).map charTok ++ [charTok 10] := by unfold replyTo; rw [ht, Adder.answer_two a b h]

/-- **Never a wrong number**: whatever the characters `t` of a call are, the reply holds the right sum, if the expression in them is a plain sum, and "error" if it is none. -/
theorem reply_right (t : List ℕ) : (∃ e v, Adder.expression t = some e ∧ Adder.IsSum e v ∧ replyTo t = (Adder.frame (Adder.decimal v)).map charTok ++ [charTok 10]) ∨
    ((¬∃ e v, Adder.expression t = some e ∧ Adder.IsSum e v) ∧ replyTo t = (Adder.frame (Adder.codes "error")).map charTok ++ [charTok 10]) := by
  have e : Adder.error = Adder.codes "error" := by decide +kernel
  rcases Adder.answer_cases t with ⟨e, v, a, b, c⟩ | ⟨a, c⟩
  · exact Or.inl ⟨e, v, a, b, by unfold replyTo; rw [c]⟩
  · exact Or.inr ⟨a, by unfold replyTo; rw [c, e]⟩

end Chip

#print axioms Chip.sum_serves
#print axioms Chip.sum_total
#print axioms Chip.sum_no_fault
#print axioms Chip.sum_chat
#print axioms Chip.reply_two
#print axioms Chip.reply_right
