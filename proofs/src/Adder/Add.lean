/-
Adder.Add: the second loop of the program.  It goes over the characters of the expression from the last to the first and adds each digit to the number of the cell that belongs to its place.
-/
import Adder.Read
import Mathlib.Data.List.GetD

namespace Adder

open Step32 (Reg State)
open Sha (get put word sto adr at' at_next adr_toNat adr_add adr_inj word_far word_same)

/-- the numbers of the first `n` cells, each at its place -/
def cells (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 10 ^ i

theorem cells_swap {f g : ℕ → ℕ} {n k : ℕ} (hk : k < n) (h : ∀ i, i < n → i ≠ k → g i = f i) : cells g n + f k * 10 ^ k = cells f n + g k * 10 ^ k := by
  unfold cells
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hk), ← Finset.sum_erase_add (Finset.range n) (fun i => f i * 10 ^ i) (Finset.mem_range.mpr hk)]
  rw [Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)]]
  ring

theorem read_none {t : List ℕ} (h : read t = none) : ∀ l : List ℕ, read (l ++ t) = none := by
  intro l
  induction l with
  | nil => exact h
  | cons c l ih => show (read (l ++ t)).bind (more c) = none; rw [ih]; rfl
theorem total_none {e : List ℕ} {j : ℕ} (h : read (e.drop j) = none) : total e = none := by
  have := read_none h (e.take j)
  rw [List.take_append_drop] at this
  unfold total; rw [this]; rfl
theorem drop_one {e : List ℕ} {j : ℕ} (h : j < e.length) : e.drop j = e.getD j 0 :: e.drop (j + 1) := by rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem _ _ h]

/-- The program stands at the beginning of the loop: `j` characters of the expression `e` are left, and `a` is what is known of those that were read. -/
structure AddAt (T : ℕ → Word) (e : List ℕ) (j : ℕ) (a : St) (ρ : Reg → Word) (m : Word → Byte) : Prop where
  mem : Mem T m
  r7 : ρ 7 = adr (8 * e.length)
  r28 : ρ 28 = adr (8 * j)
  r29 : ρ 29 = adr (8 * a.k)
  r11 : ρ 11 = adr a.s
  r14 : ρ 14 = adr 10
  r15 : ρ 15 = adr 2
  r17 : ρ 17 = adr 1
  le : j ≤ e.length
  room : e.length ≤ 1280
  chars : ∀ i, i < e.length → chr m i = adr (e.getD i 0)
  small : ∀ c ∈ e, c < 256
  known : read (e.drop j) = some a
  places : a.k ≤ e.length - j
  mode : a.s ≤ 2
  bound : ∀ i, i < e.length → (num m i).toNat ≤ 9 * (e.length - j)
  sum : cells (fun i => (num m i).toNat) e.length = a.v
  less : a.v < 10 ^ (e.length - j)

section
variable {T : ℕ → Word} {e : List ℕ} {j : ℕ} {a : St} {ρ : Reg → Word} {m : Word → Byte}

/-- the next character -/
theorem AddAt.char (h : AddAt T e (j + 1) a ρ m) : e.getD j 0 < 256 := by
  have := h.le
  rw [List.getD_eq_getElem _ _ (by omega)]; exact h.small _ (List.getElem_mem _)

/-- everything was read, and no number came at the end: no plain sum -/
theorem AddAt.empty (h : AddAt T e 0 a ρ m) (s0 : a.s = 0) : total e = none ∧ ∃ ρ', Walk 3 5 ⟨ρ, at' 39, m⟩ ⟨ρ', at' 83, m⟩ ∧ ρ' 10 = adr 101 ∧ ρ' 17 = adr 1 := by
  refine ⟨?_, _, regs (xs := [.jp w39 63, .jp w63 82, .on w82]) h.mem.code (by decide +kernel) ⟨?_, ?_, trivial, trivial⟩ rfl rfl rfl rfl, rfl, h.r17⟩
  · have := h.known
    rw [List.drop_zero] at this
    unfold total; rw [this, Option.bind_some, ite_eq_left s0]
  · show Step32.cond .eq (ρ 28) (adr 0) = true
    rw [h.r28]; decide
  · show Step32.cond .eq (ρ 11) (adr 0) = true
    rw [h.r11, s0]; decide

/-- everything was read: the sum stands in the cells -/
theorem AddAt.full (h : AddAt T e 0 a ρ m) (s0 : a.s ≠ 0) : total e = some a.v ∧ 0 < e.length ∧
    ∃ ρ', Walk 3 5 ⟨ρ, at' 39, m⟩ ⟨ρ', at' 65, m⟩ ∧ ρ' 7 = adr (8 * e.length) ∧ ρ' 28 = adr 0 ∧ ρ' 11 = adr 0 ∧ ρ' 14 = adr 10 ∧ ρ' 17 = adr 1 := by
  have sm := h.mode
  refine ⟨?_, ?_, _, regs (xs := [.jp w39 63, .on w63, .on w64]) h.mem.code (by decide +kernel) ⟨?_, ?_, trivial, trivial⟩ rfl rfl rfl rfl, h.r7, h.r28, rfl, h.r14, h.r17⟩
  · have := h.known
    rw [List.drop_zero] at this
    unfold total; rw [this, Option.bind_some, ite_eq_right s0]
  · rcases Nat.eq_zero_or_pos e.length with c | c
    · have := h.known
      rw [List.eq_nil_of_length_eq_zero c] at this
      simp only [List.drop_zero, read, Option.some.injEq] at this; subst this; exact absurd rfl s0
    · exact c
  · show Step32.cond .eq (ρ 28) (adr 0) = true
    rw [h.r28]; decide
  · show Step32.cond .eq (ρ 11) (adr 0) = false
    rw [h.r11, cond_eq (by omega) (by norm_num)]; exact decide_eq_false s0

section
variable (h : AddAt T e (j + 1) a ρ m)
include h

theorem AddAt.more_left : Step32.cond .eq (ρ 28) (adr 0) = false := by
  have := h.le; have := h.room
  rw [h.r28, cond_eq (by omega) (by norm_num)]; exact decide_eq_false (by omega)
theorem AddAt.back : ρ 28 + (0xff8#12).signExtend 32 = adr (8 * j) := by
  have := h.le; have := h.room
  rw [h.r28, adr_less (k := 8) (by decide), less_eq (by omega) (by omega) (by norm_num)]; congr 1
theorem AddAt.at_char : (ρ 28 + (0xff8#12).signExtend 32 + (0#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 28 + (0xff8#12).signExtend 32 + (0#12).signExtend 32).toNat < 0x8800 := by
  have := h.le; have := h.room
  rw [h.back, adr_sx (k := 0) (by decide), adr_toNat (by omega)]; omega
theorem AddAt.load : word m (ρ 28 + (0xff8#12).signExtend 32 + (0#12).signExtend 32) = adr (e.getD j 0) := by
  rw [h.back, adr_sx (k := 0) (by decide)]; exact h.chars j (by have := h.le; omega)
theorem AddAt.is_digit (b : Bool) (hb : decide (48 ≤ e.getD j 0 ∧ e.getD j 0 < 58) = b) : Step32.cond .ltu (word m (ρ 28 + (0xff8#12).signExtend 32 + (0#12).signExtend 32) + (0xfd0#12).signExtend 32) (ρ 14) = b := by
  have c := h.char
  rw [h.load, h.r14, adr_less (k := 48) (by decide), cond_ltu (less_lt _ _) (by norm_num), ← hb]
  exact decide_eq_decide.mpr (less_ten (by omega) (by norm_num) (by norm_num))
theorem AddAt.is_plus (b : Bool) (hb : decide (e.getD j 0 = 43) = b) : Step32.cond .eq (word m (ρ 28 + (0xff8#12).signExtend 32 + (0#12).signExtend 32) + (0xfd5#12).signExtend 32) (adr 0) = b := by
  have c := h.char
  rw [h.load, adr_less (k := 43) (by decide), cond_eq (less_lt _ _) (by norm_num), ← hb]
  exact decide_eq_decide.mpr (less_zero (by omega) (by norm_num) (by norm_num))
theorem AddAt.is_blank (b : Bool) (hb : decide (e.getD j 0 = 32) = b) : Step32.cond .eq (word m (ρ 28 + (0xff8#12).signExtend 32 + (0#12).signExtend 32) + (0xfe0#12).signExtend 32) (adr 0) = b := by
  have c := h.char
  rw [h.load, adr_less (k := 32) (by decide), cond_eq (less_lt _ _) (by norm_num), ← hb]
  exact decide_eq_decide.mpr (less_zero (by omega) (by norm_num) (by norm_num))
theorem AddAt.is_line (b : Bool) (hb : decide (e.getD j 0 ≠ 10) = b) : Step32.cond .ne (word m (ρ 28 + (0xff8#12).signExtend 32 + (0#12).signExtend 32)) (ρ 14) = b := by
  have c := h.char
  rw [h.load, h.r14, cond_ne (by omega) (by norm_num), ← hb]
theorem AddAt.is_mode {k : ℕ} (hk : k ≤ 2) (b : Bool) (hb : decide (a.s = k) = b) : Step32.cond .eq (ρ 11) (adr k) = b := by
  have c := h.mode
  rw [h.r11, cond_eq (by omega) (by omega), ← hb]

theorem AddAt.read_next : read (e.drop j) = more (e.getD j 0) a := by
  have := h.le
  rw [drop_one (by omega)]; show (read (e.drop (j + 1))).bind _ = _; rw [h.known, Option.bind_some]

/-- a character that no plain sum has -/
theorem AddAt.odd (n1 : ¬(48 ≤ e.getD j 0 ∧ e.getD j 0 < 58)) (n2 : e.getD j 0 ≠ 43) (n3 : e.getD j 0 ≠ 32) (n4 : e.getD j 0 ≠ 10) :
    total e = none ∧ ∃ ρ', Walk 11 23 ⟨ρ, at' 39, m⟩ ⟨ρ', at' 83, m⟩ ∧ ρ' 10 = adr 101 ∧ ρ' 17 = adr 1 := by
  refine ⟨total_none (j := j) ?_, _, regs (xs := [.on w39, .on w40, .on w41, .on w42, .on w43, .on w44, .on w45, .on w46, .on w47, .jp w48 82, .on w82]) h.mem.code (by decide +kernel)
    ⟨h.more_left, trivial, h.at_char, trivial, h.is_digit _ (decide_eq_false n1), trivial, h.is_plus _ (decide_eq_false n2), trivial, h.is_blank _ (decide_eq_false n3), h.is_line _ (decide_eq_true n4), trivial, trivial⟩ rfl rfl rfl rfl, rfl, h.r17⟩
  rw [h.read_next]; unfold more; rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right (by omega)]

/-- a digit behind a blank: two numbers without a plus sign -/
theorem AddAt.twice (n1 : 48 ≤ e.getD j 0 ∧ e.getD j 0 < 58) (s2 : a.s = 2) : total e = none ∧ ∃ ρ', Walk 7 15 ⟨ρ, at' 39, m⟩ ⟨ρ', at' 83, m⟩ ∧ ρ' 10 = adr 101 ∧ ρ' 17 = adr 1 := by
  refine ⟨total_none (j := j) ?_, _, regs (xs := [.on w39, .on w40, .on w41, .on w42, .jp w43 56, .jp w56 82, .on w82]) h.mem.code (by decide +kernel)
    ⟨h.more_left, trivial, h.at_char, trivial, h.is_digit _ (decide_eq_true n1), ?_, trivial, trivial⟩ rfl rfl rfl rfl, rfl, h.r17⟩
  · rw [h.read_next]; unfold more; rw [ite_eq_left n1, ite_eq_left s2]
  · show Step32.cond .eq (ρ 11) (ρ 15) = true
    rw [h.r15]; exact h.is_mode le_rfl _ (decide_eq_true s2)

/-- a plus sign without a number behind it -/
theorem AddAt.lone (n2 : e.getD j 0 = 43) (s0 : a.s = 0) : total e = none ∧ ∃ ρ', Walk 9 19 ⟨ρ, at' 39, m⟩ ⟨ρ', at' 83, m⟩ ∧ ρ' 10 = adr 101 ∧ ρ' 17 = adr 1 := by
  refine ⟨total_none (j := j) ?_, _, regs (xs := [.on w39, .on w40, .on w41, .on w42, .on w43, .on w44, .jp w45 52, .jp w52 82, .on w82]) h.mem.code (by decide +kernel)
    ⟨h.more_left, trivial, h.at_char, trivial, h.is_digit _ (decide_eq_false (by omega)), trivial, h.is_plus _ (decide_eq_true n2), h.is_mode (by norm_num) _ (decide_eq_true s0), trivial, trivial⟩ rfl rfl rfl rfl, rfl, h.r17⟩
  rw [h.read_next, n2, more_plus, ite_eq_left s0]

/-- a plus sign: the next digit is a unit again -/
theorem AddAt.plus (n2 : e.getD j 0 = 43) (s0 : a.s ≠ 0) : ∃ ρ' a', Walk 11 23 ⟨ρ, at' 39, m⟩ ⟨ρ', at' 39, m⟩ ∧ AddAt T e j a' ρ' m := by
  have hl := h.le
  refine ⟨_, ⟨a.v, 0, 0⟩, regs (xs := [.on w39, .on w40, .on w41, .on w42, .on w43, .on w44, .jp w45 52, .on w52, .on w53, .on w54, .jp w55 39]) h.mem.code (by decide +kernel)
    ⟨h.more_left, trivial, h.at_char, trivial, h.is_digit _ (decide_eq_false (by omega)), trivial, h.is_plus _ (decide_eq_true n2), h.is_mode (by norm_num) _ (decide_eq_false s0), trivial, trivial, rfl, trivial⟩ rfl rfl rfl rfl, ?_⟩
  exact { mem := h.mem, r7 := h.r7, r28 := h.back, r29 := rfl, r11 := rfl, r14 := h.r14, r15 := h.r15, r17 := h.r17, le := by omega, room := h.room, chars := h.chars, small := h.small
          known := by rw [h.read_next, n2, more_plus, ite_eq_right s0]
          places := Nat.zero_le _, mode := by norm_num, bound := fun i hi => (h.bound i hi).trans (by omega), sum := h.sum
          less := h.less.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)) }

/-- a blank or a line end -/
theorem AddAt.blank (n3 : Blank (e.getD j 0)) : ∃ n ρ' a', n < 13 ∧ Walk (n + 1) 26 ⟨ρ, at' 39, m⟩ ⟨ρ', at' 39, m⟩ ∧ AddAt T e j a' ρ' m := by
  have hl := h.le
  have sm := h.mode
  have n1 : ¬(48 ≤ e.getD j 0 ∧ e.getD j 0 < 58) := by rcases n3 with c | c <;> omega
  have n2 : e.getD j 0 ≠ 43 := by rcases n3 with c | c <;> omega
  have key : ∀ ρ' : Reg → Word, ρ' 7 = ρ 7 → ρ' 28 = ρ 28 + (0xff8#12).signExtend 32 → ρ' 29 = ρ 29 → ρ' 11 = adr (if a.s = 0 then 0 else 2) → ρ' 14 = ρ 14 → ρ' 15 = ρ 15 → ρ' 17 = ρ 17 →
      AddAt T e j ⟨a.v, a.k, if a.s = 0 then 0 else 2⟩ ρ' m := fun ρ' e7 e28 e29 e11 e14 e15 e17 =>
    { mem := h.mem, r7 := e7.trans h.r7, r28 := e28.trans h.back, r29 := e29.trans h.r29, r11 := e11, r14 := e14.trans h.r14, r15 := e15.trans h.r15, r17 := e17.trans h.r17, le := by omega, room := h.room, chars := h.chars, small := h.small
      known := by rw [h.read_next, more_blank n3]
      places := h.places.trans (by omega), mode := by show (if a.s = 0 then 0 else 2) ≤ 2; split_ifs <;> omega, bound := fun i hi => (h.bound i hi).trans (by omega), sum := h.sum
      less := h.less.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)) }
  by_cases c : e.getD j 0 = 32
  · by_cases s0 : a.s = 0
    · refine ⟨9, _, _, by norm_num, (regs (xs := [.on w39, .on w40, .on w41, .on w42, .on w43, .on w44, .on w45, .on w46, .jp w47 49, .jp w49 39]) h.mem.code (by decide +kernel)
        ⟨h.more_left, trivial, h.at_char, trivial, h.is_digit _ (decide_eq_false n1), trivial, h.is_plus _ (decide_eq_false n2), trivial, h.is_blank _ (decide_eq_true c), h.is_mode (by norm_num) _ (decide_eq_true s0), trivial⟩ rfl rfl rfl rfl).le (by decide),
        key _ rfl rfl rfl ?_ rfl rfl rfl⟩
      rw [ite_eq_left s0, ← s0]; exact h.r11
    · refine ⟨11, _, _, by norm_num, (regs (xs := [.on w39, .on w40, .on w41, .on w42, .on w43, .on w44, .on w45, .on w46, .jp w47 49, .on w49, .on w50, .jp w51 39]) h.mem.code (by decide +kernel)
        ⟨h.more_left, trivial, h.at_char, trivial, h.is_digit _ (decide_eq_false n1), trivial, h.is_plus _ (decide_eq_false n2), trivial, h.is_blank _ (decide_eq_true c), h.is_mode (by norm_num) _ (decide_eq_false s0), trivial, rfl, trivial⟩ rfl rfl rfl rfl).le (by decide),
        key _ rfl rfl rfl ?_ rfl rfl rfl⟩
      rw [ite_eq_right s0]; rfl
  · have c : e.getD j 0 = 10 := n3.resolve_left c
    by_cases s0 : a.s = 0
    · refine ⟨10, _, _, by norm_num, (regs (xs := [.on w39, .on w40, .on w41, .on w42, .on w43, .on w44, .on w45, .on w46, .on w47, .on w48, .jp w49 39]) h.mem.code (by decide +kernel)
        ⟨h.more_left, trivial, h.at_char, trivial, h.is_digit _ (decide_eq_false n1), trivial, h.is_plus _ (decide_eq_false n2), trivial, h.is_blank _ (decide_eq_false (by omega)), h.is_line _ (decide_eq_false (not_not.mpr c)), h.is_mode (by norm_num) _ (decide_eq_true s0), trivial⟩ rfl rfl rfl rfl).le (by decide),
        key _ rfl rfl rfl ?_ rfl rfl rfl⟩
      rw [ite_eq_left s0, ← s0]; exact h.r11
    · refine ⟨12, _, _, by norm_num, (regs (xs := [.on w39, .on w40, .on w41, .on w42, .on w43, .on w44, .on w45, .on w46, .on w47, .on w48, .on w49, .on w50, .jp w51 39]) h.mem.code (by decide +kernel)
        ⟨h.more_left, trivial, h.at_char, trivial, h.is_digit _ (decide_eq_false n1), trivial, h.is_plus _ (decide_eq_false n2), trivial, h.is_blank _ (decide_eq_false (by omega)), h.is_line _ (decide_eq_false (not_not.mpr c)), h.is_mode (by norm_num) _ (decide_eq_false s0),
          trivial, rfl, trivial⟩ rfl rfl rfl rfl).le (by decide), key _ rfl rfl rfl ?_ rfl rfl rfl⟩
      rw [ite_eq_right s0]; rfl

/-- a digit is added to the cell of its place -/
theorem AddAt.digit (n1 : 48 ≤ e.getD j 0 ∧ e.getD j 0 < 58) (s2 : a.s ≠ 2) : ∃ ρ' m' a', Walk 12 26 ⟨ρ, at' 39, m⟩ ⟨ρ', at' 39, m'⟩ ∧ AddAt T e j a' ρ' m' := by
  have hl := h.le
  have hr := h.room
  have pl := h.places
  have kl : a.k < e.length := by omega
  have a4 : ρ 29 + (4#12).signExtend 32 = adr (8 * a.k + 4) := by rw [h.r29, adr_sx (k := 4) (by decide)]
  obtain ⟨d, hd⟩ : ∃ d, e.getD j 0 = 48 + d := ⟨e.getD j 0 - 48, by omega⟩
  have v3 : word m (ρ 28 + (0xff8#12).signExtend 32 + (0#12).signExtend 32) + (0xfd0#12).signExtend 32 = adr d := by
    rw [h.load, adr_less (k := 48) (by decide), less_eq (by omega) (by omega) (by norm_num), hd]; congr 1; omega
  have bk := h.bound a.k kl
  have v4 : word m (ρ 29 + (4#12).signExtend 32) + adr d = adr ((num m a.k).toNat + d) := by
    rw [a4]; show num m a.k + _ = _; rw [← adr_add, adr_self]
  have path := regs (xs := [.on w39, .on w40, .on w41, .on w42, .jp w43 56, .on w56, .on w57, .on w58, .on w59, .on w60, .on w61, .jp w62 39]) (ρ := ρ) (i := 39) h.mem.code (by decide +kernel)
    ⟨h.more_left, trivial, h.at_char, trivial, h.is_digit _ (decide_eq_true n1), by show Step32.cond .eq (ρ 11) (ρ 15) = false; rw [h.r15]; exact h.is_mode le_rfl _ (decide_eq_false s2), trivial,
      by show (ρ 29 + (4#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 29 + (4#12).signExtend 32).toNat < 0x8800; rw [a4, adr_toNat (by omega)]; omega, trivial,
      by show (ρ 29 + (4#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 29 + (4#12).signExtend 32).toNat < 0x8000; rw [a4, adr_toNat (by omega)]; omega, trivial, rfl, trivial⟩ rfl rfl rfl rfl
  refine ⟨_, _, ⟨a.v + d * 10 ^ a.k, a.k + 1, 1⟩, path, ?_⟩
  show AddAt _ _ _ _ _ (sto m (ρ 29 + (4#12).signExtend 32) (word m (ρ 29 + (4#12).signExtend 32) + (word m (ρ 28 + (0xff8#12).signExtend 32 + (0#12).signExtend 32) + (0xfd0#12).signExtend 32)))
  rw [v3, v4, a4]
  have same : ((num (sto m (adr (8 * a.k + 4)) (adr ((num m a.k).toNat + d))) a.k).toNat : ℕ) = (num m a.k).toNat + d := by rw [num_same (by omega), adr_toNat (by omega)]
  have far : ∀ i, i < e.length → i ≠ a.k → num (sto m (adr (8 * a.k + 4)) (adr ((num m a.k).toNat + d))) i = num m i := fun i hi ne => num_far (by omega) (by omega) ne _
  exact { mem := h.mem.sto (by omega) (by omega) _, r7 := h.r7, r28 := h.back
          r29 := by show ρ 29 + (8#12).signExtend 32 = _; rw [h.r29, adr_sx (k := 8) (by decide)]; congr 1
          r11 := rfl, r14 := h.r14, r15 := h.r15, r17 := h.r17, le := by omega, room := h.room
          chars := fun i hi => by rw [chr_num (by omega) (by omega)]; exact h.chars i hi
          small := h.small
          known := by rw [h.read_next, hd, more_digit (by omega), ite_eq_right s2]
          places := by show a.k + 1 ≤ _; omega
          mode := by norm_num
          bound := fun i hi => by
            have := h.bound i hi
            by_cases c : i = a.k
            · rw [c, same]; omega
            · rw [far i hi c]; omega
          sum := by
            have sw := cells_swap (f := fun i => (num m i).toNat) (g := fun i => (num (sto m (adr (8 * a.k + 4)) (adr ((num m a.k).toNat + d))) i).toNat) kl fun i hi ne => by rw [far i hi ne]
            beta_reduce at sw
            rw [same, h.sum, add_mul] at sw
            show _ = a.v + d * 10 ^ a.k
            omega
          less := by
            have l1 := h.less
            have l2 : 10 ^ a.k ≤ 10 ^ (e.length - (j + 1)) := Nat.pow_le_pow_right (by norm_num) pl
            have l3 : 10 ^ (e.length - j) = 10 * 10 ^ (e.length - (j + 1)) := by rw [← pow_succ']; congr 1; omega
            have l4 : d * 10 ^ a.k ≤ 9 * 10 ^ (e.length - (j + 1)) := Nat.mul_le_mul (by omega) l2
            show a.v + d * 10 ^ a.k < 10 ^ (e.length - j)
            rw [l3]; omega }

end

end

end Adder
