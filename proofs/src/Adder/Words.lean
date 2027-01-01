/-
Adder.Words: the operations of the program on words that are given as natural numbers, and the memory that the program uses: cells of two words each, from address 0 on, and the text of the call.
-/
import Adder.Path
import Adder.Spec

namespace Adder

open Step32 (Reg State)
open Sha (get put word sto adr at' at_next adr_toNat adr_add adr_inj word_far word_same)

/-! ### operations -/

theorem adr_sx {n k : ℕ} {imm : BitVec 12} (h : imm.signExtend 32 = adr k) : adr n + imm.signExtend 32 = adr (n + k) := by rw [h, adr_add]
theorem adr_down {n k : ℕ} (h : k ≤ n) (hk : k ≤ 2 ^ 32) : adr (n + (2 ^ 32 - k)) = adr (n - k) := by rw [← adr_add]; exact Sha.adr_sub h hk

theorem alu_add (a b : Word) : Step32.alu .add a b = a + b := rfl
theorem alu_and {n : ℕ} (h : n < 2 ^ 32) : Step32.alu .and (adr n) ((255#12).signExtend 32) = adr (n % 256) := by
  show adr n &&& _ = _
  rw [show (255#12).signExtend 32 = adr (2 ^ 8 - 1) from by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, adr_toNat h, adr_toNat (by norm_num), adr_toNat (by omega), Nat.and_two_pow_sub_one_eq_mod]
theorem alu_srl {n : ℕ} (h : n < 2 ^ 32) : Step32.alu .srl (adr n) ((8#5).setWidth 32) = adr (n / 256) := by
  show adr n >>> (((8#5).setWidth 32 : Word).toNat % 32) = _
  rw [show ((8#5).setWidth 32 : Word).toNat % 32 = 8 from by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, adr_toNat h, adr_toNat (by omega), Nat.shiftRight_eq_div_pow]
theorem ofInt_nat (n : ℕ) : Step32.ofInt (n : ℤ) = adr n := by unfold Step32.ofInt adr; exact BitVec.ofInt_natCast 32 n
theorem alu_divu {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) : Step32.alu .divu (adr a) (adr b) = adr (a / b) := by
  have n0 : adr b ≠ 0 := fun h => h0 (adr_inj hb (by norm_num) h)
  show (if adr b = 0 then _ else Step32.ofInt ((adr a).toNat / (adr b).toNat)) = _
  rw [ite_eq_right n0, adr_toNat ha, adr_toNat hb, ← ofInt_nat]; norm_cast
theorem alu_remu {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) : Step32.alu .remu (adr a) (adr b) = adr (a % b) := by
  have n0 : adr b ≠ 0 := fun h => h0 (adr_inj hb (by norm_num) h)
  show (if adr b = 0 then _ else Step32.ofInt ((adr a).toNat % (adr b).toNat)) = _
  rw [ite_eq_right n0, adr_toNat ha, adr_toNat hb, ← ofInt_nat]; norm_cast

theorem cond_ne {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Step32.cond .ne (adr a) (adr b) = decide (a ≠ b) := by
  show decide (adr a ≠ adr b) = _
  exact decide_eq_decide.mpr ⟨fun h e => h (by rw [e]), fun h e => h (adr_inj ha hb e)⟩
theorem cond_eq {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Step32.cond .eq (adr a) (adr b) = decide (a = b) := by
  show decide (adr a = adr b) = _
  exact decide_eq_decide.mpr ⟨fun e => adr_inj ha hb e, fun e => by rw [e]⟩
theorem cond_ltu {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Step32.cond .ltu (adr a) (adr b) = decide (a < b) := by
  show decide ((adr a).toNat < (adr b).toNat) = _
  rw [adr_toNat ha, adr_toNat hb]

/-- a number minus a constant, as the machine has it: below 0 it begins again at 2 ^ 32 -/
def less (c k : ℕ) : ℕ := (c + (2 ^ 32 - k)) % 2 ^ 32
theorem less_lt (c k : ℕ) : less c k < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
theorem less_eq {c k : ℕ} (hc : c < 2 ^ 31) (hk : k ≤ c) (h0 : 0 < k) : less c k = c - k := by unfold less; omega
theorem less_zero {c k : ℕ} (hc : c < 2 ^ 31) (hk : k < 2 ^ 31) (h0 : 0 < k) : less c k = 0 ↔ c = k := by unfold less; omega
theorem less_ten {c k : ℕ} (hc : c < 2 ^ 31) (hk : k < 2 ^ 31) (h0 : 0 < k) : less c k < 10 ↔ k ≤ c ∧ c < k + 10 := by unfold less; omega
theorem adr_mod (n : ℕ) : adr (n % 2 ^ 32) = adr n := by unfold adr; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
theorem adr_less {c k : ℕ} {imm : BitVec 12} (h : imm.signExtend 32 = adr (2 ^ 32 - k)) : adr c + imm.signExtend 32 = adr (less c k) := by rw [adr_sx h]; exact (adr_mod _).symm

theorem get0 (ρ : Reg → Word) : get ρ 0 = adr 0 := rfl
theorem get_ne {ρ : Reg → Word} {r : Reg} (h : r ≠ 0) : get ρ r = ρ r := ite_eq_right h

/-! ### the memory -/

/-- the character in cell `i` -/
def chr (m : Word → Byte) (i : ℕ) : Word := word m (adr (8 * i))
/-- the number in cell `i` -/
def num (m : Word → Byte) (i : ℕ) : Word := word m (adr (8 * i + 4))

/-- the program stands in the code memory, and the text `T` in the text buffer -/
structure Mem (T : ℕ → Word) (m : Word → Byte) : Prop where
  code : Code m
  text : ∀ i, i < 512 → word m (adr (0x8000 + 4 * i)) = T i

theorem Mem.sto {T : ℕ → Word} {m : Word → Byte} (M : Mem T m) {n : ℕ} (h4 : n % 4 = 0) (h : n + 4 ≤ 0x8000) (v : Word) : Mem T (sto m (adr n) v) :=
  ⟨M.code.sto v (by rw [adr_toNat (by omega)]; exact h4) (by rw [adr_toNat (by omega)]; omega), fun i hi => by rw [word_far v (by omega) (by omega) (by omega)]; exact M.text i hi⟩

theorem chr_num {m : Word → Byte} {i j : ℕ} (hi : i < 2000) (hj : j < 2000) (v : Word) : chr (sto m (adr (8 * j + 4)) v) i = chr m i := word_far v (by omega) (by omega) (by omega)
theorem num_chr {m : Word → Byte} {i j : ℕ} (hi : i < 2000) (hj : j < 2000) (v : Word) : num (sto m (adr (8 * j)) v) i = num m i := word_far v (by omega) (by omega) (by omega)
theorem chr_same {m : Word → Byte} {j : ℕ} (hj : j < 2000) (v : Word) : chr (sto m (adr (8 * j)) v) j = v := word_same v (by omega)
theorem num_same {m : Word → Byte} {j : ℕ} (hj : j < 2000) (v : Word) : num (sto m (adr (8 * j + 4)) v) j = v := word_same v (by omega)
theorem chr_far {m : Word → Byte} {i j : ℕ} (hi : i < 2000) (hj : j < 2000) (h : i ≠ j) (v : Word) : chr (sto m (adr (8 * j)) v) i = chr m i := word_far v (by omega) (by omega) (by omega)
theorem num_far {m : Word → Byte} {i j : ℕ} (hi : i < 2000) (hj : j < 2000) (h : i ≠ j) (v : Word) : num (sto m (adr (8 * j + 4)) v) i = num m i := word_far v (by omega) (by omega) (by omega)

/-! ### the characters of the call -/

/-- the four bytes of a word, the lowest first -/
def bytes (w : ℕ) : List ℕ := [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]
/-- the bytes of the last `n` words of the rows 1 to 80, which end before word 324 of the buffer -/
def words (T : ℕ → Word) : ℕ → List ℕ
  | 0 => []
  | n + 1 => bytes (T (324 - (n + 1))).toNat ++ words T n
/-- the characters that stand in `l`: the zeros only fill up the rows -/
def seen (l : List ℕ) : List ℕ := l.filter (· ≠ 0)
/-- **The characters of the call**: the rows 1 to 80 of the text buffer, without the zeros that fill them up -/
def chars (T : ℕ → Word) : List ℕ := seen (words T 320)

/-- the search for the expression, character by character: `g` signs '>' have to come, and then `acc` was read -/
def find : ℕ → List ℕ → List ℕ → Option (List ℕ)
  | _, _, [] => none
  | g + 1, acc, c :: t => if c = 62 then find g acc t else find (g + 1) acc t
  | 0, acc, c :: t => if c = 60 then some acc else find 0 (acc ++ [c]) t

theorem find_zero : ∀ (t acc : List ℕ), find 0 acc t = if 60 ∈ t then some (acc ++ t.takeWhile (· ≠ 60)) else none := by
  intro t
  induction t with
  | nil => intro acc; simp [find]
  | cons c t ih =>
    intro acc
    unfold find
    by_cases h : c = 60
    · rw [ite_eq_left h, ite_eq_left (by simp [h])]; simp [h]
    · rw [ite_eq_right h, ih]
      have e : (60 ∈ c :: t) ↔ 60 ∈ t := by simp [Ne.symm h]
      by_cases h6 : 60 ∈ t
      · rw [ite_eq_left h6, ite_eq_left (e.mpr h6)]; simp [h]
      · rw [ite_eq_right h6, ite_eq_right (fun x => h6 (e.mp x))]
theorem find_succ (g : ℕ) (acc : List ℕ) : ∀ t : List ℕ, find (g + 1) acc t = find g acc ((t.dropWhile (· ≠ 62)).drop 1) := by
  intro t
  induction t with
  | nil => cases g <;> rfl
  | cons c t ih =>
    show (if c = 62 then find g acc t else find (g + 1) acc t) = _
    by_cases h : c = 62
    · rw [ite_eq_left h]; simp [h]
    · rw [ite_eq_right h, ih]; simp [h]
theorem find_expression (t : List ℕ) : find 2 [] t = expression t := by
  rw [find_succ, find_succ, find_zero]; rfl

end Adder
