/-
Adder.Spec: what the program has to answer.  Characters are numbers: '+' is 43, '0' to '9' are 48 to 57, '<' is 60, '>' is 62, a blank is 32, a line end 10; the numbers 256 to 259 stand for the four marks of the conversation.
-/
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace Adder

/-- what stands in `t` behind the next `n` signs '>' -/
def behind : ℕ → List ℕ → List ℕ
  | 0, t => t
  | n + 1, t => behind n ((t.dropWhile (· ≠ 62)).drop 1)

/-- **The expression of a call** with the text `t`: what stands behind the second '>' up to the next '<', if there is one -/
def expression (t : List ℕ) : Option (List ℕ) := if 60 ∈ behind 2 t then some ((behind 2 t).takeWhile (· ≠ 60)) else none

/-- the number that a list of digits stands for, the highest digit first -/
def value (ds : List ℕ) : ℕ := Nat.ofDigits 10 ds.reverse

/-- a number as it stands in an expression: its digits, and blanks before and behind them -/
structure Term where
  left : List ℕ
  digits : List ℕ
  right : List ℕ

/-- a blank or a line end -/
def Blank (c : ℕ) : Prop := c = 32 ∨ c = 10

structure Term.Ok (a : Term) : Prop where
  left : ∀ c ∈ a.left, Blank c
  some : a.digits ≠ []
  digits : ∀ d ∈ a.digits, d < 10
  right : ∀ c ∈ a.right, Blank c

/-- the characters of a number -/
def Term.text (a : Term) : List ℕ := a.left ++ a.digits.map (48 + ·) ++ a.right

/-- **A plain sum**: `t` is the text of one or more numbers with plus signs between them, and `v` is the sum of these numbers. -/
def IsSum (t : List ℕ) (v : ℕ) : Prop :=
  ∃ (a : Term) (as : List Term), (∀ b ∈ a :: as, b.Ok) ∧ t = a.text ++ as.flatMap (fun b => 43 :: b.text) ∧ v = ((a :: as).map fun b => value b.digits).sum

/-- the decimal digits of `v` as characters, the highest first -/
def decimal (v : ℕ) : List ℕ := if v = 0 then [48] else (Nat.digits 10 v).reverse.map (48 + ·)

/-- "error" -/
def error : List ℕ := [101, 114, 114, 111, 114]

/-- what is printed around the result: the author's calculator prints the same, line end, <tool_response>, line end, the result, line end, </tool_response>, line end, <think>, two line ends, </think>, line end -/
def frame (s : List ℕ) : List ℕ := [10, 256, 10] ++ s ++ [10, 257, 10, 258, 10, 10, 259, 10]

/-! ### reading an expression from its end -/

/-- what is known of the characters read so far, from the right: the sum `v` of their digits, each at its place; the number `k` of digits of the number that is being read; and `s`: 0, a number has to come; 1, a number is being read; 2, a
number was read and a blank before it -/
structure St where
  v : ℕ
  k : ℕ
  s : ℕ
  deriving DecidableEq

/-- one more character, to the left of those that were read -/
def more (c : ℕ) (a : St) : Option St :=
  if 48 ≤ c ∧ c < 58 then (if a.s = 2 then none else some ⟨a.v + (c - 48) * 10 ^ a.k, a.k + 1, 1⟩)
  else if c = 43 then (if a.s = 0 then none else some ⟨a.v, 0, 0⟩)
  else if c = 32 ∨ c = 10 then some ⟨a.v, a.k, if a.s = 0 then 0 else 2⟩
  else none

def read : List ℕ → Option St
  | [] => some ⟨0, 0, 0⟩
  | c :: t => (read t).bind (more c)

/-- the sum, if the text is a plain sum -/
def total (t : List ℕ) : Option ℕ := (read t).bind fun a => if a.s = 0 then none else some a.v

theorem value_cons (d : ℕ) (ds : List ℕ) : value (d :: ds) = value ds + d * 10 ^ ds.length := by
  unfold value; rw [List.reverse_cons, Nat.ofDigits_append, List.length_reverse, Nat.ofDigits_singleton]; ring

theorem more_digit {d : ℕ} (h : d < 10) (a : St) : more (48 + d) a = if a.s = 2 then none else some ⟨a.v + d * 10 ^ a.k, a.k + 1, 1⟩ := by
  unfold more; rw [ite_eq_left ⟨by omega, by omega⟩, show 48 + d - 48 = d by omega]
theorem more_plus (a : St) : more 43 a = if a.s = 0 then none else some ⟨a.v, 0, 0⟩ := by unfold more; rw [ite_eq_right (by omega), ite_eq_left rfl]
theorem more_blank {c : ℕ} (h : Blank c) (a : St) : more c a = some ⟨a.v, a.k, if a.s = 0 then 0 else 2⟩ := by
  unfold more; rw [ite_eq_right (by rcases h with rfl | rfl <;> omega), ite_eq_right (by rcases h with rfl | rfl <;> omega), ite_eq_left (show c = 32 ∨ c = 10 from h)]

/-- blanks before a sum, digits -/
theorem read_blanks (t : List ℕ) (a : St) (h : read t = some a) : ∀ l : List ℕ, (∀ c ∈ l, Blank c) → ∃ s, read (l ++ t) = some ⟨a.v, a.k, s⟩ ∧ (a.s = 0 → s = 0) ∧ (a.s ≠ 0 → s ≠ 0) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨a.s, h, id, id⟩
  | cons c l ih =>
    intro hl
    obtain ⟨s, e, h0, h1⟩ := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
    refine ⟨if s = 0 then 0 else 2, ?_, fun h => ?_, fun h => ?_⟩
    · show (read (l ++ t)).bind (more c) = _
      rw [e, Option.bind_some, more_blank (hl c (by simp))]
    · rw [ite_eq_left (h0 h)]
    · rw [ite_eq_right (h1 h)]; omega
theorem read_digits (t : List ℕ) (a : St) (h : read t = some a) (h0 : a.s = 0) (k0 : a.k = 0) : ∀ ds : List ℕ, ds ≠ [] → (∀ d ∈ ds, d < 10) → read (ds.map (48 + ·) ++ t) = some ⟨a.v + value ds, ds.length, 1⟩ := by
  intro ds
  induction ds with
  | nil => intro h; exact absurd rfl h
  | cons d ds ih =>
    intro _ hd
    have h1 := hd d (by simp)
    show (read (ds.map (48 + ·) ++ t)).bind (more (48 + d)) = _
    by_cases e : ds = []
    · subst e
      show (read t).bind (more (48 + d)) = _
      rw [h, Option.bind_some, more_digit h1, ite_eq_right (by omega), k0, value_cons]; simp [value]
    · rw [ih e fun x hx => hd x (List.mem_cons_of_mem _ hx), Option.bind_some, more_digit h1, ite_eq_right (by simp), value_cons, List.length_cons]
      simp only [Option.some.injEq, St.mk.injEq, and_true]; ring

theorem read_term {a : Term} (ha : a.Ok) (t : List ℕ) (b : St) (h : read t = some b) (h0 : b.s = 0) (k0 : b.k = 0) : ∃ s, read (a.text ++ t) = some ⟨b.v + value a.digits, a.digits.length, s⟩ ∧ s ≠ 0 := by
  obtain ⟨s, e, s0, _⟩ := read_blanks t b h a.right ha.right
  have e2 := read_digits (a.right ++ t) _ e (s0 h0) k0 a.digits ha.some ha.digits
  obtain ⟨s', e3, _, s1⟩ := read_blanks _ _ e2 a.left ha.left
  refine ⟨s', ?_, s1 (by simp)⟩
  unfold Term.text; rw [List.append_assoc, List.append_assoc]; exact e3

theorem read_terms : ∀ as : List Term, (∀ b ∈ as, b.Ok) → read (as.flatMap fun b => 43 :: b.text) = some ⟨(as.map fun b => value b.digits).sum, 0, 0⟩ := by
  intro as
  induction as with
  | nil => intro _; rfl
  | cons a as ih =>
    intro h
    obtain ⟨s, e, hs⟩ := read_term (h a (by simp)) _ _ (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) rfl rfl
    rw [List.flatMap_cons]
    show (read (a.text ++ _)).bind (more 43) = _
    rw [e, Option.bind_some, more_plus, ite_eq_right hs, List.map_cons, List.sum_cons]
    simp only [Option.some.injEq, St.mk.injEq, and_true]; ring

/-- what the three places of `s` say of the text that was read -/
theorem read_shape : ∀ (t : List ℕ) (a : St), read t = some a → (a.s = 0 ∧ a.k = 0 ∧ ∃ (l : List ℕ) (as : List Term), (∀ c ∈ l, Blank c) ∧ (∀ b ∈ as, b.Ok) ∧ t = l ++ as.flatMap (fun b => 43 :: b.text) ∧ a.v = (as.map fun b => value b.digits).sum) ∨
    ((a.s = 1 ∨ a.s = 2) ∧ ∃ (b : Term) (as : List Term), (a.s = 1 → b.left = []) ∧ (∀ c ∈ b :: as, c.Ok) ∧ t = b.text ++ as.flatMap (fun b => 43 :: b.text) ∧ a.v = ((b :: as).map fun b => value b.digits).sum ∧ a.k = b.digits.length) := by
  intro t
  induction t with
  | nil => intro a h; simp only [read, Option.some.injEq] at h; subst h; exact Or.inl ⟨rfl, rfl, [], [], by simp, by simp, rfl, rfl⟩
  | cons c t ih =>
    intro a h
    obtain ⟨p, hp, hm⟩ := Option.bind_eq_some_iff.mp h
    have P := ih p hp
    unfold more at hm
    split_ifs at hm with h1 h2 h3 h4 h5 h6
    · -- a digit
      simp only [Option.some.injEq] at hm; subst hm
      refine Or.inr ⟨Or.inl rfl, ?_⟩
      rcases P with ⟨_, k0, l, as, hl, has, rfl, hv⟩ | ⟨hs, b, as, hb, hok, rfl, hv, hk⟩
      · refine ⟨⟨[], [c - 48], l⟩, as, fun _ => rfl, fun x hx => ?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨by simp, by simp, by simp; omega, hl⟩
          · exact has x hx
        · simp [Term.text]; omega
        · simp [hv, k0, value]; ring
        · simp [k0]
      · have s1 : p.s = 1 := hs.resolve_right h2
        have ob := hok b (by simp)
        refine ⟨⟨[], (c - 48) :: b.digits, b.right⟩, as, fun _ => rfl, fun x hx => ?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨by simp, by simp, fun d hd => ?_, ob.right⟩
            rcases List.mem_cons.mp hd with rfl | hd
            · omega
            · exact ob.digits d hd
          · exact hok x (List.mem_cons_of_mem _ hx)
        · simp [Term.text, hb s1]; omega
        · simp only [List.map_cons, List.sum_cons, value_cons, hv, hk]; ring
        · simp [hk]
    · -- a plus sign
      simp only [Option.some.injEq] at hm; subst hm; subst h3
      refine Or.inl ⟨rfl, rfl, ?_⟩
      rcases P with ⟨s0, _⟩ | ⟨_, b, as, _, hok, rfl, hv, _⟩
      · exact absurd s0 h4
      · exact ⟨[], b :: as, by simp, hok, by simp, hv⟩
    · -- a blank before nothing or before a plus sign
      simp only [Option.some.injEq] at hm; subst hm
      rcases P with ⟨_, k0, l, as, hl, has, rfl, hv⟩ | ⟨hs, _⟩
      · refine Or.inl ⟨rfl, k0, c :: l, as, fun x hx => ?_, has, by simp, hv⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h5
        · exact hl x hx
      · omega
    · -- a blank before a number
      simp only [Option.some.injEq] at hm; subst hm
      rcases P with ⟨s0, _⟩ | ⟨_, b, as, hb, hok, rfl, hv, hk⟩
      · exact absurd s0 h6
      · have ob := hok b (by simp)
        refine Or.inr ⟨Or.inr rfl, ⟨c :: b.left, b.digits, b.right⟩, as, fun h => by simp at h, fun x hx => ?_, by simp [Term.text], hv, hk⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨fun d hd => ?_, ob.some, ob.digits, ob.right⟩
          rcases List.mem_cons.mp hd with rfl | hd
          · exact h5
          · exact ob.left d hd
        · exact hok x (List.mem_cons_of_mem _ hx)

/-- **The reading is right**: it finds the sum exactly when the text is a plain sum. -/
theorem total_iff {t : List ℕ} {v : ℕ} : total t = some v ↔ IsSum t v := by
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    rcases read_shape t a ha with ⟨s0, _⟩ | ⟨_, b, as, _, hok, e, hv, _⟩
    · exact absurd s0 h0
    · exact ⟨b, as, hok, e, hv⟩
  · rintro ⟨a, as, hok, rfl, rfl⟩
    obtain ⟨s, e, hs⟩ := read_term (hok a (by simp)) _ _ (read_terms as fun b hb => hok b (List.mem_cons_of_mem _ hb)) rfl rfl
    unfold total
    rw [e, Option.bind_some, ite_eq_right hs, List.map_cons, List.sum_cons]
    simp only [Option.some.injEq]; ring

/-- **The answer to a call with the text `t`**: in its frame the sum, if the expression of the call is a plain sum, and "error" if not -/
def answer (t : List ℕ) : List ℕ := frame (match (expression t).bind total with | some v => decimal v | none => error)

/-- **The right sum or "error", never a wrong number.** -/
theorem answer_cases (t : List ℕ) : (∃ e v, expression t = some e ∧ IsSum e v ∧ answer t = frame (decimal v)) ∨ ((¬∃ e v, expression t = some e ∧ IsSum e v) ∧ answer t = frame error) := by
  cases h : (expression t).bind total with
  | some v =>
    obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Or.inl ⟨e, v, h1, total_iff.mp h2, by unfold answer; rw [h]⟩
  | none =>
    refine Or.inr ⟨fun ⟨e, v, h1, h2⟩ => ?_, by unfold answer; rw [h]⟩
    rw [h1, Option.bind_some, total_iff.mpr h2] at h; simp at h

theorem answer_sum {t e : List ℕ} {v : ℕ} (h1 : expression t = some e) (h2 : IsSum e v) : answer t = frame (decimal v) := by
  unfold answer; rw [h1, Option.bind_some, total_iff.mpr h2]

/-! ### two numbers -/

/-- the characters of a text -/
def codes (s : String) : List ℕ := s.toList.map Char.toNat

/-- the decimal digits of `v`, the highest first -/
def digitsOf (v : ℕ) : List ℕ := if v = 0 then [0] else (Nat.digits 10 v).reverse

theorem decimal_eq (v : ℕ) : decimal v = (digitsOf v).map (48 + ·) := by unfold decimal digitsOf; split_ifs <;> rfl
theorem value_digits (v : ℕ) : value (digitsOf v) = v := by
  unfold value digitsOf
  by_cases h : v = 0
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h, List.reverse_reverse, Nat.ofDigits_digits]
theorem digits_ok (v : ℕ) : digitsOf v ≠ [] ∧ ∀ d ∈ digitsOf v, d < 10 := by
  unfold digitsOf
  by_cases h : v = 0
  · rw [ite_eq_left h]; exact ⟨by simp, by simp⟩
  · rw [ite_eq_right h]
    exact ⟨fun c => h (Nat.digits_eq_nil_iff_eq_zero.mp (List.reverse_eq_nil_iff.mp c)), fun d hd => Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)⟩

/-- **Two numbers.**  If the model writes a call with the expression `a+b` or `a + b`, in the form that the chat asks for, then the answer holds the decimal digits of the sum. -/
theorem answer_two (a b : ℕ) {plus : List ℕ} (h : plus = codes "+" ∨ plus = codes " + ") :
    answer (codes "\n<function=calc>\n<parameter=expression>\n" ++ decimal a ++ plus ++ decimal b ++ codes "\n</parameter>\n</function>\n") = frame (decimal (a + b)) := by
  have hd : codes "\n<function=calc>\n<parameter=expression>\n" = [10, 60, 102, 117, 110, 99, 116, 105, 111, 110, 61, 99, 97, 108, 99, 62, 10, 60, 112, 97, 114, 97, 109, 101, 116, 101, 114, 61, 101, 120, 112, 114, 101, 115, 115, 105, 111, 110, 62, 10] := by decide +kernel
  have tl : codes "\n</parameter>\n</function>\n" = [10, 60, 47, 112, 97, 114, 97, 109, 101, 116, 101, 114, 62, 10, 60, 47, 102, 117, 110, 99, 116, 105, 111, 110, 62, 10] := by decide +kernel
  have pl : ∃ l r : List ℕ, plus = r ++ [43] ++ l ∧ (∀ c ∈ r, Blank c) ∧ ∀ c ∈ l, Blank c := by
    rcases h with rfl | rfl
    · exact ⟨[], [], by decide +kernel, by simp, by simp⟩
    · exact ⟨[32], [32], by decide +kernel, by simp [Blank], by simp [Blank]⟩
  obtain ⟨l, r, rfl, hr, hl⟩ := pl
  have no : ∀ v, ∀ c ∈ decimal v, c ≠ 60 := fun v c hc => by
    rw [decimal_eq] at hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; have := (digits_ok v).2 d hd; omega
  have blank : ∀ c, Blank c → c ≠ 60 := fun c h => by rcases h with rfl | rfl <;> norm_num
  have e1 : expression (codes "\n<function=calc>\n<parameter=expression>\n" ++ decimal a ++ (r ++ [43] ++ l) ++ decimal b ++ codes "\n</parameter>\n</function>\n") = some (10 :: (decimal a ++ (r ++ [43] ++ l) ++ decimal b ++ [10])) := by
    rw [hd, tl, List.append_assoc, List.append_assoc, List.append_assoc]
    have bh : ∀ x : List ℕ, behind 2 ([10, 60, 102, 117, 110, 99, 116, 105, 111, 110, 61, 99, 97, 108, 99, 62, 10, 60, 112, 97, 114, 97, 109, 101, 116, 101, 114, 61, 101, 120, 112, 114, 101, 115, 115, 105, 111, 110, 62, 10] ++ x) = 10 :: x := fun x => rfl
    unfold expression
    rw [bh, ite_eq_left (by simp)]
    have split : (10 :: (decimal a ++ (r ++ [43] ++ l ++ (decimal b ++ [10, 60, 47, 112, 97, 114, 97, 109, 101, 116, 101, 114, 62, 10, 60, 47, 102, 117, 110, 99, 116, 105, 111, 110, 62, 10])))) =
        (10 :: (decimal a ++ (r ++ [43] ++ l) ++ decimal b ++ [10])) ++ 60 :: [47, 112, 97, 114, 97, 109, 101, 116, 101, 114, 62, 10, 60, 47, 102, 117, 110, 99, 116, 105, 111, 110, 62, 10] := by simp
    rw [split, List.takeWhile_append_of_pos]
    · simp
    · intro c hc
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
      refine decide_eq_true ?_
      rcases hc with rfl | ((hc | ((hc | rfl) | hc)) | hc) | rfl
      · norm_num
      · exact no a c hc
      · exact blank c (hr c hc)
      · norm_num
      · exact blank c (hl c hc)
      · exact no b c hc
      · norm_num
  refine answer_sum e1 ⟨⟨[10], digitsOf a, r⟩, [⟨l, digitsOf b, [10]⟩], fun x hx => ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by simp [Blank], (digits_ok a).1, (digits_ok a).2, hr⟩
    · rw [List.mem_singleton.mp hx]; exact ⟨hl, (digits_ok b).1, (digits_ok b).2, by simp [Blank]⟩
  · simp [Term.text, decimal_eq]
  · simp [value_digits]

/-! ### examples, by evaluation -/

example : answer (codes "\n<function=calc>\n<parameter=expression>\n123 + 456\n</parameter>\n</function>\n") = frame (codes "579") := by decide +kernel
example : answer (codes "\n<function=calc>\n<parameter=expression>\n99999999999999999999 + 1 + 007\n</parameter>\n</function>\n") = frame (codes "100000000000000000007") := by decide +kernel
example : answer (codes "\n<function=calc>\n<parameter=expression>\n1000 - 1\n</parameter>\n</function>\n") = frame (codes "error") := by decide +kernel
example : decimal 2026 = codes "2026" := by decide +kernel

end Adder
