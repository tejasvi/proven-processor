/-
Adder.Print: the other loops of the program: the carry from place to place, the zeros in front, and the digits that are printed.
-/
import Adder.Add

namespace Adder

open Step32 (Reg State)
open Sha (get put word sto adr at' at_next adr_toNat adr_add adr_inj word_far word_same)

/-! ### the numbers of the cells, and decimal digits -/

theorem cells_cut {f : ℕ → ℕ} {k n : ℕ} (h : k ≤ n) (z : ∀ l, k ≤ l → l < n → f l = 0) : cells f n = cells f k := by
  unfold cells
  refine (Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)) fun i hi no => ?_).symm
  rw [z i (by by_contra c; exact no (Finset.mem_range.mpr (by omega))) (Finset.mem_range.mp hi), zero_mul]
theorem cells_digits (f : ℕ → ℕ) (n : ℕ) : cells f n = Nat.ofDigits 10 ((List.range n).map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cells at ih ⊢
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, Nat.ofDigits_append, List.length_map, List.length_range, List.map_singleton, Nat.ofDigits_singleton]; ring

/-- the characters of the digits in the cells `i`, `i - 1`, …, 0 -/
def down (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [48 + f 0]
  | i + 1 => (48 + f (i + 1)) :: down f i

theorem down_eq (f : ℕ → ℕ) (i : ℕ) : down f i = ((List.range (i + 1)).map f).reverse.map (48 + ·) := by
  induction i with
  | zero => rfl
  | succ i ih => show _ :: down f i = _; rw [ih, List.range_succ (n := i + 1), List.map_append, List.reverse_append]; rfl

/-- the digits in the cells are the decimal digits of the sum, if the highest is not 0 or is the only one -/
theorem decimal_down {f : ℕ → ℕ} {i : ℕ} (small : ∀ l, l ≤ i → f l < 10) (top : f i ≠ 0 ∨ i = 0) : decimal (cells f (i + 1)) = down f i := by
  by_cases z : f i = 0
  · obtain rfl := top.resolve_left (not_not.mpr z)
    have : cells f (0 + 1) = 0 := by unfold cells; simp [z]
    rw [this]; unfold decimal down; rw [ite_eq_left rfl, z]
  · have l0 : (List.range (i + 1)).map f ≠ [] := by simp
    have dg := Nat.digits_ofDigits 10 (by norm_num) ((List.range (i + 1)).map f) (fun l hl => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl; exact small k (by have := List.mem_range.mp hk; omega))
      (fun _ => by rw [List.getLast_map]; simp [List.getLast_range, z])
    rw [← cells_digits] at dg
    have n0 : cells f (i + 1) ≠ 0 := fun c => by rw [c, Nat.digits_zero] at dg; exact l0 dg.symm
    unfold decimal; rw [ite_eq_right n0, dg, down_eq]

/-! ### the carry -/

/-- The program stands at the beginning of the loop with the carry `c` for cell `i`.  There are `n` cells, and `v` is the sum. -/
structure CarryAt (T : ℕ → Word) (n v i c : ℕ) (ρ : Reg → Word) (m : Word → Byte) : Prop where
  mem : Mem T m
  r7 : ρ 7 = adr (8 * n)
  r28 : ρ 28 = adr (8 * i)
  r11 : ρ 11 = adr c
  r14 : ρ 14 = adr 10
  r17 : ρ 17 = adr 1
  lt : i < n
  room : n ≤ 1280
  low : ∀ l, l < i → (num m l).toNat < 10
  bound : ∀ l, l < n → (num m l).toNat ≤ 11520
  carry : c ≤ 1280
  sum : cells (fun l => (num m l).toNat) n + c * 10 ^ i = v
  less : v < 10 ^ n

/-- The program looks for the highest digit: the cells from `k` on hold 0. -/
structure SkipAt (T : ℕ → Word) (v n k : ℕ) (ρ : Reg → Word) (m : Word → Byte) : Prop where
  mem : Mem T m
  r28 : ρ 28 = adr (8 * k)
  r17 : ρ 17 = adr 1
  pos : 0 < k
  le : k ≤ n
  room : n ≤ 1280
  digits : ∀ l, l < n → (num m l).toNat < 10
  zeros : ∀ l, k ≤ l → l < n → (num m l).toNat = 0
  sum : cells (fun l => (num m l).toNat) n = v

/-- The program stands at the call that prints the digit of cell `i`; the digits `q` were printed. -/
structure PrintAt (T : ℕ → Word) (v i : ℕ) (q : List ℕ) (ρ : Reg → Word) (m : Word → Byte) : Prop where
  mem : Mem T m
  r10 : ρ 10 = adr (48 + (num m i).toNat)
  r28 : ρ 28 = adr (8 * i)
  r17 : ρ 17 = adr 1
  lt : i < 1280
  digits : ∀ l, l ≤ i → (num m l).toNat < 10
  rest : decimal v = q ++ down (fun l => (num m l).toNat) i

section
variable {T : ℕ → Word} {n v i c k : ℕ} {q : List ℕ} {ρ : Reg → Word} {m : Word → Byte}

theorem CarryAt.goes (h : CarryAt T n v i c ρ m) : ∃ ρ' m', (i + 1 < n ∧ ∃ c', Walk 7 35 ⟨ρ, at' 65, m⟩ ⟨ρ', at' 65, m'⟩ ∧ CarryAt T n v (i + 1) c' ρ' m') ∨
    (i + 1 = n ∧ Walk 7 35 ⟨ρ, at' 65, m⟩ ⟨ρ', at' 72, m'⟩ ∧ SkipAt T v n n ρ' m') := by
  have hl := h.lt
  have hr := h.room
  have hc := h.carry
  have bi := h.bound i hl
  have a4 : ρ 28 + (4#12).signExtend 32 = adr (8 * i + 4) := by rw [h.r28, adr_sx (k := 4) (by decide)]
  have v0 : word m (ρ 28 + (4#12).signExtend 32) + ρ 11 = adr ((num m i).toNat + c) := by
    rw [a4, h.r11]; show num m i + _ = _; rw [← adr_add, adr_self]
  have v1 : Step32.alu .divu (word m (ρ 28 + (4#12).signExtend 32) + ρ 11) (ρ 14) = adr (((num m i).toNat + c) / 10) := by rw [v0, h.r14, alu_divu (by omega) (by norm_num) (by norm_num)]
  have v2 : Step32.alu .remu (word m (ρ 28 + (4#12).signExtend 32) + ρ 11) (ρ 14) = adr (((num m i).toNat + c) % 10) := by rw [v0, h.r14, alu_remu (by omega) (by norm_num) (by norm_num)]
  have r28 : ρ 28 + (8#12).signExtend 32 = adr (8 * (i + 1)) := by rw [h.r28, adr_sx (k := 8) (by decide)]; congr 1
  have ok1 : (ρ 28 + (4#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 28 + (4#12).signExtend 32).toNat < 0x8800 := by rw [a4, adr_toNat (by omega)]; omega
  have ok2 : (ρ 28 + (4#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 28 + (4#12).signExtend 32).toNat < 0x8000 := by rw [a4, adr_toNat (by omega)]; omega
  have br : ∀ b, decide (8 * (i + 1) ≠ 8 * n) = b → Step32.cond .ne (ρ 28 + (8#12).signExtend 32) (ρ 7) = b := fun b hb => by rw [r28, h.r7, cond_ne (by omega) (by omega), hb]
  -- the memory behind the store
  have mem' := h.mem.sto (n := 8 * i + 4) (by omega) (by omega) (adr (((num m i).toNat + c) % 10))
  have same : (num (sto m (adr (8 * i + 4)) (adr (((num m i).toNat + c) % 10))) i).toNat = ((num m i).toNat + c) % 10 := by rw [num_same (by omega), adr_toNat (by omega)]
  have far : ∀ l, l < n → l ≠ i → num (sto m (adr (8 * i + 4)) (adr (((num m i).toNat + c) % 10))) l = num m l := fun l hl' ne => num_far (by omega) (by omega) ne _
  have low' : ∀ l, l < i + 1 → (num (sto m (adr (8 * i + 4)) (adr (((num m i).toNat + c) % 10))) l).toNat < 10 := fun l hl' => by
    by_cases e : l = i
    · rw [e, same]; omega
    · rw [far l (by omega) e]; exact h.low l (by omega)
  have sum' : cells (fun l => (num (sto m (adr (8 * i + 4)) (adr (((num m i).toNat + c) % 10))) l).toNat) n + ((num m i).toNat + c) / 10 * 10 ^ (i + 1) = v := by
    have sw := cells_swap (f := fun l => (num m l).toNat) (g := fun l => (num (sto m (adr (8 * i + 4)) (adr (((num m i).toNat + c) % 10))) l).toNat) hl fun l hl' ne => by rw [far l hl' ne]
    beta_reduce at sw
    rw [same] at sw
    have s := h.sum
    have e : ((num m i).toNat + c) % 10 * 10 ^ i + ((num m i).toNat + c) / 10 * 10 ^ (i + 1) = (num m i).toNat * 10 ^ i + c * 10 ^ i := by
      rw [pow_succ', ← mul_assoc, ← add_mul, ← add_mul]; congr 1; omega
    omega
  by_cases e : i + 1 = n
  · have path := regs (xs := [.on w65, .on w66, .on w67, .on w68, .on w69, .on w70, .on w71]) (ρ := ρ) (i := 65) h.mem.code (by decide +kernel) ⟨ok1, trivial, trivial, trivial, ok2, trivial, br false (decide_eq_false (by omega)), trivial⟩ rfl rfl rfl rfl
    refine ⟨_, _, Or.inr ⟨e, path, ?_⟩⟩
    show SkipAt _ _ _ _ _ (sto m (ρ 28 + (4#12).signExtend 32) (Step32.alu .remu (word m (ρ 28 + (4#12).signExtend 32) + ρ 11) (ρ 14)))
    rw [v2, a4]
    have c0 : ((num m i).toNat + c) / 10 = 0 := by
      by_contra ne
      have l := h.less
      have : 10 ^ n ≤ ((num m i).toNat + c) / 10 * 10 ^ (i + 1) := by rw [e]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ne)
      omega
    exact { mem := mem', r28 := by show ρ 28 + (8#12).signExtend 32 = _; rw [r28, e]
            r17 := h.r17, pos := by omega, le := le_rfl, room := hr, digits := fun l hl' => low' l (by omega), zeros := fun l a b => by omega
            sum := by rw [c0, zero_mul, add_zero] at sum'; exact sum' }
  · have path := regs (xs := [.on w65, .on w66, .on w67, .on w68, .on w69, .on w70, .jp w71 65]) (ρ := ρ) (i := 65) h.mem.code (by decide +kernel) ⟨ok1, trivial, trivial, trivial, ok2, trivial, br true (decide_eq_true (by omega)), trivial⟩ rfl rfl rfl rfl
    refine ⟨_, _, Or.inl ⟨by omega, ((num m i).toNat + c) / 10, path, ?_⟩⟩
    show CarryAt _ _ _ _ _ _ (sto m (ρ 28 + (4#12).signExtend 32) (Step32.alu .remu (word m (ρ 28 + (4#12).signExtend 32) + ρ 11) (ρ 14)))
    rw [v2, a4]
    exact { mem := mem', r7 := h.r7, r28 := r28, r11 := v1, r14 := h.r14, r17 := h.r17, lt := by omega, room := hr, low := low'
            bound := fun l hl' => by
              by_cases e : l = i
              · rw [e, same]; omega
              · rw [far l hl' e]; exact h.bound l hl'
            carry := by omega, sum := sum', less := h.less }

theorem SkipAt.goes (h : SkipAt T v n k ρ m) : ∃ ρ', (1 < k ∧ Walk 4 8 ⟨ρ, at' 72, m⟩ ⟨ρ', at' 72, m⟩ ∧ SkipAt T v n (k - 1) ρ' m) ∨
    (∃ s, s < 5 ∧ Walk (s + 1) 11 ⟨ρ, at' 72, m⟩ ⟨ρ', at' 77, m⟩ ∧ PrintAt T v (k - 1) [] ρ' m) := by
  have hp := h.pos
  have hl := h.le
  have hr := h.room
  have dk := h.digits (k - 1) (by omega)
  have b28 : ρ 28 + (0xff8#12).signExtend 32 = adr (8 * (k - 1)) := by rw [h.r28, adr_less (k := 8) (by decide), less_eq (by omega) (by omega) (by norm_num)]; congr 1; omega
  have a4 : ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32 = adr (8 * (k - 1) + 4) := by rw [b28, adr_sx (k := 4) (by decide)]
  have ld : word m (ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32) = adr (num m (k - 1)).toNat := by rw [a4, adr_self]; rfl
  have ok1 : (ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32).toNat < 0x8800 := by rw [a4, adr_toNat (by omega)]; omega
  have b1 : ∀ b, decide ((num m (k - 1)).toNat ≠ 0) = b → Step32.cond .ne (word m (ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32)) (adr 0) = b := fun b hb => by rw [ld, cond_ne (by omega) (by norm_num), hb]
  have b2 : ∀ b, decide (8 * (k - 1) ≠ 0) = b → Step32.cond .ne (ρ 28 + (0xff8#12).signExtend 32) (adr 0) = b := fun b hb => by rw [b28, cond_ne (by omega) (by norm_num), hb]
  have pr : ∀ ρ' : Reg → Word, ρ' 10 = word m (ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32) + (0x30#12).signExtend 32 → ρ' 28 = ρ 28 + (0xff8#12).signExtend 32 → ρ' 17 = ρ 17 →
      ((num m (k - 1)).toNat ≠ 0 ∨ k - 1 = 0) → PrintAt T v (k - 1) [] ρ' m := fun ρ' e10 e28 e17 top =>
    { mem := h.mem, r10 := by rw [e10, ld, adr_sx (k := 48) (by decide), Nat.add_comm], r28 := e28.trans b28, r17 := e17.trans h.r17, lt := by omega
      digits := fun l hl' => h.digits l (by omega)
      rest := by
        have cut : cells (fun l => (num m l).toNat) n = cells (fun l => (num m l).toNat) (k - 1 + 1) := cells_cut (by omega) fun l a b => h.zeros l (by omega) b
        rw [← h.sum, cut, List.nil_append]
        exact decimal_down (fun l hl' => h.digits l (by omega)) top }
  by_cases d0 : (num m (k - 1)).toNat = 0
  · by_cases k0 : k - 1 = 0
    · exact ⟨_, Or.inr ⟨4, by norm_num, (regs (xs := [.on w72, .on w73, .on w74, .on w75, .on w76]) h.mem.code (by decide +kernel) ⟨trivial, ok1, b1 _ (decide_eq_false (not_not.mpr d0)), b2 _ (decide_eq_false (by omega)), trivial, trivial⟩ rfl rfl rfl rfl).le (by decide),
        pr _ rfl rfl rfl (Or.inr k0)⟩⟩
    · refine ⟨_, Or.inl ⟨by omega, regs (xs := [.on w72, .on w73, .on w74, .jp w75 72]) h.mem.code (by decide +kernel) ⟨trivial, ok1, b1 _ (decide_eq_false (not_not.mpr d0)), b2 _ (decide_eq_true (by omega)), trivial⟩ rfl rfl rfl rfl, ?_⟩⟩
      exact { mem := h.mem, r28 := b28, r17 := h.r17, pos := by omega, le := by omega, room := hr, digits := h.digits
              zeros := fun l a b => by
                by_cases e : l = k - 1
                · rw [e]; exact d0
                · exact h.zeros l (by omega) b
              sum := h.sum }
  · exact ⟨_, Or.inr ⟨3, by norm_num, (regs (xs := [.on w72, .on w73, .jp w74 76, .on w76]) h.mem.code (by decide +kernel) ⟨trivial, ok1, b1 _ (decide_eq_true d0), trivial, trivial⟩ rfl rfl rfl rfl).le (by decide), pr _ rfl rfl rfl (Or.inl d0)⟩⟩

/-- behind a digit the next one is printed -/
theorem PrintAt.goes (h : PrintAt T v (i + 1) q ρ m) : ∃ ρ', Walk 5 11 ⟨ρ, at' 78, m⟩ ⟨ρ', at' 77, m⟩ ∧ PrintAt T v i (q ++ [48 + (num m (i + 1)).toNat]) ρ' m := by
  have hl := h.lt
  have b28 : ρ 28 + (0xff8#12).signExtend 32 = adr (8 * i) := by rw [h.r28, adr_less (k := 8) (by decide), less_eq (by omega) (by omega) (by norm_num)]; congr 1
  have a4 : ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32 = adr (8 * i + 4) := by rw [b28, adr_sx (k := 4) (by decide)]
  have ld : word m (ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32) = adr (num m i).toNat := by rw [a4, adr_self]; rfl
  refine ⟨_, regs (xs := [.on w78, .on w79, .on w80, .jp w81 76, .on w76]) h.mem.code (by decide +kernel) ⟨?_, trivial, ?_, rfl, trivial, trivial⟩ rfl rfl rfl rfl, ?_⟩
  · show Step32.cond .eq (ρ 28) (adr 0) = false
    rw [h.r28, cond_eq (by omega) (by norm_num)]; exact decide_eq_false (by omega)
  · show (ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32).toNat < 0x8800
    rw [a4, adr_toNat (by omega)]; omega
  · exact { mem := h.mem
            r10 := by show word m (ρ 28 + (0xff8#12).signExtend 32 + (4#12).signExtend 32) + (0x30#12).signExtend 32 = _; rw [ld, adr_sx (k := 48) (by decide), Nat.add_comm]
            r28 := b28, r17 := h.r17, lt := by omega, digits := fun l hl' => h.digits l (by omega)
            rest := by rw [h.rest, List.append_assoc]; rfl }

/-- behind the last digit comes the end of the frame -/
theorem PrintAt.ends (h : PrintAt T v 0 q ρ m) : decimal v = q ++ [48 + (num m 0).toNat] ∧ ∃ ρ', Walk 2 4 ⟨ρ, at' 78, m⟩ ⟨ρ', at' 92, m⟩ ∧ ρ' 10 = adr 10 ∧ ρ' 17 = adr 1 := by
  refine ⟨h.rest, _, regs (xs := [.jp w78 91, .on w91]) h.mem.code (by decide +kernel) ⟨?_, trivial, trivial⟩ rfl rfl rfl rfl, rfl, h.r17⟩
  show Step32.cond .eq (ρ 28) (adr 0) = true
  rw [h.r28]; decide

end

end Adder
