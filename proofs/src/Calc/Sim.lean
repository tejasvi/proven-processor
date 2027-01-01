/-
Calc.Sim: a run of the calculator, computed by Lean's kernel.  Registers, data memory, read-only data, text buffer and program are five large numbers, 32 bits for each register, 8 bits for each byte; so the kernel can go through thousands
of instructions.  Each of them is an instruction of `Step32` (`next_sound`).
-/
import Calc.Program
import Sha.Memory

namespace Calc

open Step32 (Reg Inst State Outcome Width)
open Sha (adr adr_toNat adr_add adr_inj at' at_next)

abbrev Word := BitVec 32

/-! ### numbers as memories -/

/-- the value is computed before it is used -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-- register `r` of the register file `g` -/
def rg (g : ℕ) (r : Reg) : Word := BitVec.ofNat 32 (g >>> (32 * r.toNat))
/-- byte `a` of the memory `m` -/
def by8 (m a : ℕ) : BitVec 8 := BitVec.ofNat 8 (m >>> (8 * a))
/-- the word at the address `a` of the memory `m` -/
def by32 (m a : ℕ) : Word := BitVec.ofNat 32 (m >>> (8 * a))
/-- the lowest `k` bits of `v` are put into `m`, from bit `b` on -/
def put (m b k v : ℕ) : ℕ := m ^^^ ((((m >>> b) ^^^ v) % 2 ^ k) <<< b)

theorem put_bit (m b k v i : ℕ) : (put m b k v).testBit i = if b ≤ i ∧ i < b + k then v.testBit (i - b) else m.testBit i := by
  unfold put
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_shiftRight]
  by_cases h : b ≤ i
  · rw [show b + (i - b) = i by omega]
    by_cases h2 : i < b + k
    · rw [ite_eq_left ⟨h, h2⟩]; simp [h, show i - b < k by omega]
    · rw [ite_eq_right (fun c => h2 c.2)]; simp [show ¬i - b < k by omega]
  · rw [ite_eq_right (fun c => h c.1)]; simp [h]

theorem rg_put (g : ℕ) (r q : Reg) (v : Word) : rg (put g (32 * r.toNat) 32 v.toNat) q = if q = r then v else rg g q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold rg
  rw [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, put_bit]
  by_cases h : q = r
  · subst h; rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left rfl, show 32 * q.toNat + i - 32 * q.toNat = i by omega]; simp [hi]; rfl
  · have ne : q.toNat ≠ r.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    rw [ite_eq_right (by omega), ite_eq_right h, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
theorem by8_put (m a k v b : ℕ) : by8 (put m (8 * a) (8 * k) v) b = if a ≤ b ∧ b < a + k then BitVec.ofNat 8 (v >>> (8 * (b - a))) else by8 m b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold by8
  rw [BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, put_bit]
  by_cases h : a ≤ b ∧ b < a + k
  · rw [ite_eq_left (by omega), ite_eq_left h, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, show 8 * b + i - 8 * a = 8 * (b - a) + i by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
/-- a word is made of its four bytes -/
theorem by32_bytes (m a : ℕ) : by8 m (a + 3) ++ by8 m (a + 2) ++ by8 m (a + 1) ++ by8 m a = by32 m a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold by8 by32
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
  have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i := by omega
  rcases this with h | h | h | h
  · simp [h, hi]
  · simp [show ¬i < 8 by omega, show i - 8 < 8 by omega, hi, show 8 * (a + 1) + (i - 8) = 8 * a + i by omega]
  · simp [show ¬i < 8 by omega, show ¬i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, hi, show 8 * (a + 2) + (i - 8 - 8) = 8 * a + i by omega]
  · simp [show ¬i < 8 by omega, show ¬i - 8 < 8 by omega, show ¬i - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 < 8 by omega, hi, show 8 * (a + 3) + (i - 8 - 8 - 8) = 8 * a + i by omega]

/-- a list of words as one number -/
def pack (l : List Word) : ℕ := l.foldr (fun w n => w.toNat + 2 ^ 32 * n) 0
theorem pack_get : ∀ (l : List Word) (i : ℕ), BitVec.ofNat 32 (pack l >>> (32 * i)) = l.getD i 0 := by
  intro l
  induction l with
  | nil => intro i; simp [pack]
  | cons w l ih =>
    intro i
    have e : pack (w :: l) = w.toNat + 2 ^ 32 * pack l := rfl
    have hw := w.isLt
    cases i with
    | zero =>
      rw [e, Nat.mul_zero, Nat.shiftRight_zero]; show _ = w
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hw
    | succ i =>
      rw [List.getD_cons_succ, ← ih i, e, show 32 * (i + 1) = 32 + 32 * i by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (_ + _) 32, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hw, Nat.zero_add]

/-! ### one instruction -/

/-- what is fixed in a run: the program, the read-only data and the text buffer, each as a number -/
structure Fixed where
  code : ℕ
  data : ℕ
  text : ℕ

/-- the memory and the place in it that belong to an address -/
def area (F : Fixed) (m a : ℕ) : Option (ℕ × ℕ) := if a < 0x8000 then some (m, a) else if a < 0x8800 then some (F.text, a - 0x8000) else if 0x20000 ≤ a ∧ a < 0x40000 then some (F.data, a - 0x20000) else none

/-- register `rd` gets the value `v` -/
def setg (g : ℕ) (rd : Reg) (v : Word) : ℕ := if rd = 0 then g else put g (32 * rd.toNat) 32 v.toNat

/-- one instruction that is no environment call: program counter, registers and data memory behind it -/
def next (F : Fixed) (i : Inst) (pc : Word) (g m : ℕ) : Option (Word × ℕ × ℕ) :=
  match i with
  | .lui rd imm => some (pc + 4, setg g rd (imm ++ 0#12), m)
  | .auipc rd imm => some (pc + 4, setg g rd (pc + (imm ++ 0#12)), m)
  | .jal rd off => let t := pc + off.signExtend 32; if t.toNat % 4 = 0 then some (t, setg g rd (pc + 4), m) else none
  | .jalr rd a imm => let t := (rg g a + imm.signExtend 32) &&& ~~~1#32; if t.toNat % 4 = 0 then some (t, setg g rd (pc + 4), m) else none
  | .branch c a b off => if Step32.cond c (rg g a) (rg g b) = true then (let t := pc + off.signExtend 32; if t.toNat % 4 = 0 then some (t, g, m) else none) else some (pc + 4, g, m)
  | .load .word _ rd a imm => let e := (rg g a + imm.signExtend 32).toNat
    if e % 4 = 0 then (match area F m e with | some (n, k) => some (pc + 4, setg g rd (by32 n k), m) | none => none) else none
  | .load .byte true rd a imm => match area F m (rg g a + imm.signExtend 32).toNat with | some (n, k) => some (pc + 4, setg g rd ((by8 n k).setWidth 32), m) | none => none
  | .store .word a b imm => let e := (rg g a + imm.signExtend 32).toNat
    if e % 4 = 0 ∧ e < 0x8000 then some (pc + 4, g, put m (8 * e) 32 (rg g b).toNat) else none
  | .store .byte a b imm => let e := (rg g a + imm.signExtend 32).toNat
    if e < 0x8000 then some (pc + 4, g, put m (8 * e) 8 (rg g b).toNat) else none
  | .opImm op rd a imm => some (pc + 4, setg g rd (Step32.alu op (rg g a) (imm.signExtend 32)), m)
  | .shiftImm op rd a sh => some (pc + 4, setg g rd (Step32.alu op (rg g a) (sh.setWidth 32)), m)
  | .op op rd a b => some (pc + 4, setg g rd (Step32.alu op (rg g a) (rg g b)), m)
  | _ => none

/-- the word at the program counter -/
def fetch (F : Fixed) (pc : ℕ) : Option Word := if pc % 4 = 0 ∧ 0x40000 ≤ pc ∧ pc < 0x80000 then some (BitVec.ofNat 32 (F.code >>> (8 * (pc - 0x40000)))) else none

/-- **The run up to the exit call**: the characters that it prints, if it comes there in at most `n` instructions -/
noncomputable def fin (F : Fixed) (n : ℕ) : ℕ → ℕ → ℕ → Option (List ℕ) :=
  Nat.rec (fun _ _ _ => none) (fun _ ih pc g m =>
    match fetch F pc with
    | none => none
    | some w => match Step32.decode w with
      | .inst .ecall => if rg g 17 = 1 then (if (rg g 10).toNat % 512 < 260 then force (pc + 4) fun pc' => (ih pc' g m).map fun l => (rg g 10).toNat % 512 :: l else none) else if rg g 17 = 93 then some [] else none
      | .inst i => (match next F i (BitVec.ofNat 32 pc) g m with
        | none => none
        | some (a, b, c) => force a.toNat fun a => force b fun b => force c fun c => ih a b c)
      | _ => none) n

end Calc
