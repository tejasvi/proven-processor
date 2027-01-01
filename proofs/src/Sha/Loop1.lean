/-
Sha.Loop1: loops, and the first loop of the program: the words of the block.
-/
import Sha.Memory

namespace Sha

open Step32 (Reg Inst State)

/-! ### loops -/

/-- a loop whose body takes `c` steps and keeps the invariant `P` -/
theorem loop {P : ℕ → State → Prop} {c n : ℕ} (h : ∀ i s, i < n → P i s → ∃ t, Step32.run c s = some t ∧ P (i + 1) t) {s : State} (h0 : P 0 s) :
    ∀ i, i ≤ n → ∃ t, Step32.run (c * i) s = some t ∧ P i t := by
  intro i
  induction i with
  | zero => intro _; exact ⟨s, rfl, h0⟩
  | succ i ih =>
    intro hi
    obtain ⟨t, h1, h2⟩ := ih (by omega)
    obtain ⟨u, h3, h4⟩ := h i t (by omega) h2
    exact ⟨u, by rw [Nat.mul_succ, run_then h1, h3], h4⟩

theorem get_ne {ρ : Reg → Word} {r : Reg} (h : r ≠ 0) : get ρ r = ρ r := ite_eq_right h

/-- the branch at the end of a loop: back to word `q`, until register 5 holds the number in register 6 -/
theorem exec_bne {p q n E : ℕ} {off : BitVec 13} {ρ : Reg → Word} {m : Word → Byte} (h5 : ρ 5 = adr n) (h6 : ρ 6 = adr E) (hn : n < 2 ^ 32) (hE : E < 2 ^ 32)
    (hq : at' p + off.signExtend 32 = at' q) (hq' : q < 136) :
    Step32.exec (.branch .ne 5 6 off) ⟨ρ, at' p, m⟩ = .next ⟨ρ, at' (if n = E then p + 1 else q), m⟩ := by
  have a : (at' q).toNat % 4 = 0 := by rw [at_toNat hq']; omega
  show (if Step32.cond .ne (ρ 5) (ρ 6) = true then Step32.jump ⟨ρ, at' p, m⟩ (at' p + off.signExtend 32) else .next ⟨ρ, at' p + 4, m⟩) = _
  rw [h5, h6, hq, at_next]
  by_cases h : n = E
  · have d : Step32.cond .ne (adr n) (adr E) = false := by rw [h]; simp [Step32.cond]
    rw [d, ite_eq_left h]; rfl
  · have d : Step32.cond .ne (adr n) (adr E) = true := by
      have : adr n ≠ adr E := fun e => h (adr_inj hn hE e)
      simpa [Step32.cond] using this
    rw [d, ite_eq_right h, ite_eq_left rfl]
    unfold Step32.jump; rw [ite_eq_left a]

/-- the end of the first two loops: store the word, go to the next address, branch -/
theorem end_store {p q n E : ℕ} {off : BitVec 13} {src : Reg} {ρ : Reg → Word} {m : Word → Byte} (F : Fixed m)
    (h : (insts.drop p).take 3 = [.store .word 5 src 0, .opImm .add 5 5 4, .branch .ne 5 6 off]) (h5 : ρ 5 = adr n) (h6 : ρ 6 = adr E) (hs : src ≠ 0) (h4 : n % 4 = 0) (hn : n + 4 ≤ 0x8000)
    (hE : E < 2 ^ 32) (hq : at' (p + 2) + off.signExtend 32 = at' q) (hq' : q < 136) :
    Step32.run 3 ⟨ρ, at' p, m⟩ = some ⟨put ρ 5 (adr (n + 4)), at' (if n + 4 = E then p + 3 else q), sto m (adr n) (ρ src)⟩ := by
  have g : ∀ j, j < 3 → insts[p + j]? = ([.store .word 5 src 0, .opImm .add 5 5 4, .branch .ne 5 6 off] : List Inst)[j]? := by
    intro j hj
    rw [← h, List.getElem?_take, ite_eq_left hj, List.getElem?_drop]
  have F' := F.sto hn (ρ src)
  have s0 := step_at F.code (g 0 (by omega)) ρ
  rw [exec_store (n := n) (by show ρ 5 + (0#12).signExtend 32 = adr n; rw [h5]; exact adr_add n 0) h4 (by omega), Nat.add_zero, at_next, get_ne hs] at s0
  have s1 := step_at F'.code (g 1 (by omega)) ρ
  rw [exec_can (i := .opImm .add 5 5 4) trivial, at_next] at s1
  have e : eff (sto m (adr n) (ρ src)) (.opImm .add 5 5 4) ρ = put ρ 5 (adr (n + 4)) := by
    show put ρ 5 (ρ 5 + (4#12).signExtend 32) = _
    rw [h5]; exact congrArg (put ρ 5) (adr_add n 4)
  rw [e] at s1
  have s2 := step_at F'.code (g 2 (by omega)) (put ρ 5 (adr (n + 4)))
  rw [exec_bne (ρ := put ρ 5 (adr (n + 4))) (p := p + 2) (n := n + 4) (E := E) (q := q) rfl h6 (by omega) hE hq hq'] at s2
  rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, run_then (run_one s0), run_then (run_one s1), run_one s2]

/-- the offset of a load, or a constant of 12 bits, extended by its sign -/
def sx (k : BitVec 12) : Word := k.signExtend 32

/-! ### the first loop: the words of the block -/

/-- four bytes, the highest first, are put together by shifts -/
theorem join_bytes (a b c d : Byte) : ((a.setWidth 32 <<< 24 ||| b.setWidth 32 <<< 16) ||| c.setWidth 32 <<< 8) ||| d.setWidth 32 = (a ++ b ++ c ++ d : Word) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i := by omega
  rcases this with h | h | h | h
  · simp [h, show i < 24 by omega, show i < 16 by omega, hi]
  · simp [show ¬i < 8 by omega, show i < 24 by omega, show i < 16 by omega, hi, show i - 8 < 32 by omega, show i - 8 < 8 by omega, BitVec.getLsbD_of_ge d i (by omega)]
  · simp [show ¬i < 8 by omega, show i < 24 by omega, show ¬i < 16 by omega, hi, show i - 8 < 32 by omega, show i - 16 < 32 by omega, show ¬i - 8 < 8 by omega,
      BitVec.getLsbD_of_ge d i (by omega), BitVec.getLsbD_of_ge c (i - 8) (by omega), show i - 8 - 8 = i - 16 by omega, show ¬8 ≤ i - 16 by omega]
  · simp [show ¬i < 8 by omega, show ¬i < 24 by omega, show ¬i < 16 by omega, hi, show i - 8 < 32 by omega, show i - 16 < 32 by omega, show i - 24 < 32 by omega, show ¬i - 8 < 8 by omega,
      show ¬i - 8 - 8 < 8 by omega, BitVec.getLsbD_of_ge d i (by omega), BitVec.getLsbD_of_ge c (i - 8) (by omega), BitVec.getLsbD_of_ge b (i - 16) (by omega), show i - 8 - 8 - 8 = i - 24 by omega]

/-- Before word `i` of the block `l` is made: the words before it stand in the memory, the bytes from there on are untouched. -/
structure Inv1 (l : List Byte) (i : ℕ) (s : State) : Prop where
  pc : s.pc = at' (if i < 16 then 3 else 16)
  fixed : Fixed s.mem
  r5 : s.reg 5 = adr (4 * i)
  r6 : s.reg 6 = adr 64
  r8 : s.reg 8 = adr 0x20000
  old : ∀ j, j < i → word s.mem (adr (4 * j)) = wordAt l j
  new : ∀ n, 4 * i ≤ n → n < 64 → s.mem (adr n) = l.getD n 0

/-- the store, the next address and the branch, behind the ten instructions that make the word -/
theorem finish1 {l : List Byte} {i : ℕ} {ρ : Reg → Word} {m : Word → Byte} (hi : i < 16) (F : Fixed m) (e5 : ρ 5 = adr (4 * i)) (e6 : ρ 6 = adr 64) (e8 : ρ 8 = adr 0x20000)
    (v : ρ 7 = wordAt l i) (old : ∀ j, j < i → word m (adr (4 * j)) = wordAt l j) (new : ∀ n, 4 * i ≤ n → n < 64 → m (adr n) = l.getD n 0) :
    ∃ t, Step32.run 3 ⟨ρ, at' 13, m⟩ = some t ∧ Inv1 l (i + 1) t := by
  have b2 := end_store (ρ := ρ) F (p := 13) (q := 3) (src := 7) (off := 0x1fd0) (by decide +kernel) e5 e6 (by decide) (by omega) (by omega) (by norm_num) (by decide) (by norm_num)
  refine ⟨_, b2, ?_, F.sto (n := 4 * i) (by omega) _, ?_, e6, e8, fun j hj => ?_, fun n h1 h2 => ?_⟩
  · show at' _ = at' _
    by_cases h : i + 1 < 16
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
  · show adr _ = adr _; rw [Nat.mul_succ]
  · show word (sto m (adr (4 * i)) (ρ 7)) _ = _
    by_cases h : j = i
    · rw [h, word_same _ (by omega), v]
    · rw [word_far _ (by omega) (by omega) (by omega)]; exact old j (by omega)
  · show sto m (adr (4 * i)) _ _ = _
    rw [sto_far _ (by omega) (by omega) (by omega)]; exact new n (by omega) h2

theorem run1 {m : Word → Byte} (hc : Code m) (ρ : Reg → Word) (c : cans m body1 ρ) : Step32.run 10 ⟨ρ, at' 3, m⟩ = some ⟨effs m body1 ρ, at' 13, m⟩ := run_seg hc body1 3 ρ (by decide +kernel) c
theorem value1 (m : Word → Byte) (ρ : Reg → Word) : effs m body1 ρ 7 =
    (((m (ρ 5 + sx 0)).setWidth 32 <<< 24 ||| (m (ρ 5 + sx 1)).setWidth 32 <<< 16) ||| (m (ρ 5 + sx 2)).setWidth 32 <<< 8) ||| (m (ρ 5 + sx 3)).setWidth 32 := rfl
theorem same1 (m : Word → Byte) (ρ : Reg → Word) : effs m body1 ρ 5 = ρ 5 ∧ effs m body1 ρ 6 = ρ 6 ∧ effs m body1 ρ 8 = ρ 8 := ⟨rfl, rfl, rfl⟩
theorem cans1 (m : Word → Byte) (ρ : Reg → Word) (c : ∀ o, o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 → can (.load .byte true 7 5 o) ρ) : cans m body1 ρ :=
  ⟨c 0 (Or.inl rfl), c 1 (Or.inr (Or.inl rfl)), c 2 (Or.inr (Or.inr (Or.inl rfl))), c 3 (Or.inr (Or.inr (Or.inr rfl))), trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem once1 {l : List Byte} (i : ℕ) (s : State) (hi : i < 16) (I : Inv1 l i s) : ∃ t, Step32.run 13 s = some t ∧ Inv1 l (i + 1) t := by
  obtain ⟨ρ, pc, m⟩ := s
  obtain ⟨hpc, F, h5, h6, h8, old, new⟩ := I
  rw [ite_eq_left hi] at hpc
  simp only at hpc F h5 h6 h8 old new
  subst hpc
  have p0 : ρ 5 + sx 0 = adr (4 * i) := by rw [h5, show sx 0 = adr 0 by decide, adr_add]; rfl
  have p1 : ρ 5 + sx 1 = adr (4 * i + 1) := by rw [h5, show sx 1 = adr 1 by decide, adr_add]
  have p2 : ρ 5 + sx 2 = adr (4 * i + 2) := by rw [h5, show sx 2 = adr 2 by decide, adr_add]
  have p3 : ρ 5 + sx 3 = adr (4 * i + 3) := by rw [h5, show sx 3 = adr 3 by decide, adr_add]
  have c : cans m body1 ρ := cans1 m ρ fun o ho => by
    show (ρ 5 + sx o).toNat < 0x8000
    rcases ho with rfl | rfl | rfl | rfl
    · rw [p0, adr_toNat (by omega)]; omega
    · rw [p1, adr_toNat (by omega)]; omega
    · rw [p2, adr_toNat (by omega)]; omega
    · rw [p3, adr_toNat (by omega)]; omega
  have v : effs m body1 ρ 7 = wordAt l i := by
    rw [value1, join_bytes, p0, p1, p2, p3, new _ (by omega) (by omega), new _ (by omega) (by omega), new _ (by omega) (by omega), new _ (by omega) (by omega)]; rfl
  obtain ⟨e5, e6, e8⟩ := same1 m ρ
  obtain ⟨t, a, b⟩ := finish1 hi F (e5.trans h5) (e6.trans h6) (e8.trans h8) v old new
  exact ⟨t, by rw [show (13 : ℕ) = 10 + 3 from rfl, run_then (run1 F.code ρ c), a], b⟩

end Sha
