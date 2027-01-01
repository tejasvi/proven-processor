/-
Sha.Memory: the memory as words at addresses that are natural numbers, and what a store changes.
-/
import Sha.Decoded

namespace Sha

open Step32 (Reg Inst State)

/-- the address `n` -/
def adr (n : ℕ) : Word := BitVec.ofNat 32 n
theorem adr_toNat {n : ℕ} (h : n < 2 ^ 32) : (adr n).toNat = n := by unfold adr; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
theorem adr_add (n k : ℕ) : adr n + adr k = adr (n + k) := (BitVec.ofNat_add n k).symm
theorem adr1 (n : ℕ) : adr n + 1 = adr (n + 1) := adr_add n 1
theorem adr2 (n : ℕ) : adr n + 2 = adr (n + 2) := adr_add n 2
theorem adr3 (n : ℕ) : adr n + 3 = adr (n + 3) := adr_add n 3
theorem adr4 (n : ℕ) : adr n + 4 = adr (n + 4) := adr_add n 4
theorem adr_sub {n k : ℕ} (h : k ≤ n) (hk : k ≤ 2 ^ 32) : adr n + adr (2 ^ 32 - k) = adr (n - k) := by
  rw [adr_add]; unfold adr; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show n + (2 ^ 32 - k) = n - k + 2 ^ 32 by omega, Nat.add_mod_right]
theorem adr_inj {n k : ℕ} (h : n < 2 ^ 32) (h' : k < 2 ^ 32) (e : adr n = adr k) : n = k := by rw [← adr_toNat h, e, adr_toNat h']

/-- a word from its four bytes, the lowest first -/
theorem word_bytes (v : Word) : v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i := by omega
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases this with h | h | h | h
  · simp [h]
  · simp [show ¬i < 8 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  · simp [show ¬i < 8 by omega, show ¬i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
  · simp [show ¬i < 8 by omega, show ¬i - 8 < 8 by omega, show ¬i - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

/-- the memory behind a store of the word `v` at address `a` -/
def sto (m : Word → Byte) (a v : Word) : Word → Byte := fun b =>
  if b = a then v.extractLsb' 0 8 else if b = a + 1 then v.extractLsb' 8 8 else if b = a + 2 then v.extractLsb' 16 8 else if b = a + 3 then v.extractLsb' 24 8 else m b

theorem exec_store {rs1 rs2 : Reg} {imm : BitVec 12} {ρ : Reg → Word} {pc : Word} {m : Word → Byte} {n : ℕ} (ha : get ρ rs1 + imm.signExtend 32 = adr n) (h4 : n % 4 = 0) (hn : n < 0x8000) :
    Step32.exec (.store .word rs1 rs2 imm) ⟨ρ, pc, m⟩ = .next ⟨ρ, pc + 4, sto m (adr n) (get ρ rs2)⟩ := by
  have t : (adr n).toNat = n := adr_toNat (by omega)
  have a : Step32.aligned .word (adr n) = true := by show decide ((adr n).toNat % 4 = 0) = true; rw [t, decide_eq_true h4]
  have b : Step32.isRam (adr n) = true := by show decide ((adr n).toNat < 0x8000) = true; rw [t, decide_eq_true hn]
  have key : ∀ a v : Word, (⟨ρ, pc, m⟩ : State).store .word a v = ⟨ρ, pc, sto m a v⟩ := fun a v => by
    unfold State.store sto; simp
  show (if (!Step32.aligned .word (get ρ rs1 + imm.signExtend 32)) = true then _ else if Step32.isRam (get ρ rs1 + imm.signExtend 32) = true then
    Step32.Outcome.next ((⟨ρ, pc, m⟩ : State).store .word (get ρ rs1 + imm.signExtend 32) (get ρ rs2)).advance else _) = _
  rw [ha, a, b, key]; rfl

/-- a byte outside of the stored word stays -/
theorem sto_far {m : Word → Byte} {n k : ℕ} (v : Word) (hn : n + 4 ≤ 2 ^ 32) (hk : k < 2 ^ 32) (h : k < n ∨ n + 4 ≤ k) : sto m (adr n) v (adr k) = m (adr k) := by
  have ne : ∀ j, j < 4 → adr k ≠ adr (n + j) := fun j hj e => by have := adr_inj hk (by omega) e; omega
  unfold sto
  rw [adr1, adr2, adr3, ite_eq_right (show adr k ≠ adr n from ne 0 (by omega)), ite_eq_right (ne 1 (by omega)), ite_eq_right (ne 2 (by omega)), ite_eq_right (ne 3 (by omega))]

/-- the word at a number address, byte by byte -/
theorem word_adr (m : Word → Byte) (n : ℕ) : word m (adr n) = m (adr (n + 3)) ++ m (adr (n + 2)) ++ m (adr (n + 1)) ++ m (adr n) := by
  unfold word; rw [adr1, adr2, adr3]

theorem word_far {m : Word → Byte} {n k : ℕ} (v : Word) (hn : n + 4 ≤ 2 ^ 32) (hk : k + 4 ≤ 2 ^ 32) (h : k + 4 ≤ n ∨ n + 4 ≤ k) : word (sto m (adr n) v) (adr k) = word m (adr k) := by
  rw [word_adr, word_adr, sto_far v hn (by omega) (by omega), sto_far v hn (by omega) (by omega), sto_far v hn (by omega) (by omega), sto_far v hn (by omega) (by omega)]

theorem word_same {m : Word → Byte} {n : ℕ} (v : Word) (hn : n + 4 ≤ 2 ^ 32) : word (sto m (adr n) v) (adr n) = v := by
  have ne : ∀ i j, i < 4 → j < 4 → i ≠ j → adr (n + i) ≠ adr (n + j) := fun i j hi hj hne e => by have := adr_inj (by omega) (by omega) e; omega
  have n0 : ∀ i, i < 4 → i ≠ 0 → adr (n + i) ≠ adr n := fun i hi h => ne i 0 hi (by omega) h
  have b0 : sto m (adr n) v (adr n) = v.extractLsb' 0 8 := ite_eq_left rfl
  have b1 : sto m (adr n) v (adr (n + 1)) = v.extractLsb' 8 8 := by
    unfold sto; rw [adr1, ite_eq_right (n0 1 (by omega) (by omega)), ite_eq_left rfl]
  have b2 : sto m (adr n) v (adr (n + 2)) = v.extractLsb' 16 8 := by
    unfold sto; rw [adr1, adr2, ite_eq_right (n0 2 (by omega) (by omega)), ite_eq_right (ne 2 1 (by omega) (by omega) (by omega)), ite_eq_left rfl]
  have b3 : sto m (adr n) v (adr (n + 3)) = v.extractLsb' 24 8 := by
    unfold sto
    rw [adr1, adr2, adr3, ite_eq_right (n0 3 (by omega) (by omega)), ite_eq_right (ne 3 1 (by omega) (by omega) (by omega)), ite_eq_right (ne 3 2 (by omega) (by omega) (by omega)), ite_eq_left rfl]
  rw [word_adr, b0, b1, b2, b3, word_bytes]

/-! ### what never changes -/

/-- the program in the code memory and the constants in the read-only data -/
structure Fixed (m : Word → Byte) : Prop where
  code : Code m
  table : ∀ i w, constants[i]? = some w → word m (adr (0x20000 + 4 * i)) = w

theorem Fixed.sto {m : Word → Byte} (F : Fixed m) {n : ℕ} (hn : n + 4 ≤ 0x8000) (v : Word) : Fixed (sto m (adr n) v) := by
  have c : constants.length = 72 := by decide
  refine ⟨fun i w h => ?_, fun i w h => ?_⟩
  · have hi : i < 136 := by rw [← program_length]; exact (List.getElem?_eq_some_iff.mp h).1
    show word _ (adr (0x40000 + 4 * i)) = w
    rw [word_far v (by omega) (by omega) (by omega)]; exact F.code i w h
  · have hi : i < 72 := by rw [← c]; exact (List.getElem?_eq_some_iff.mp h).1
    rw [word_far v (by omega) (by omega) (by omega)]; exact F.table i w h

end Sha
