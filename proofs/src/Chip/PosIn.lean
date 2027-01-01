/-
Chip.PosIn: one position of a run.  From the control state, the registers that are read, the instruction word and the memory reads follow all values
of the feed-forward parts that the choice of the next token depends on.
-/
import Chip.Sources
import Chip.Record
import Chip.Fields
import Chip.Branch
import Chip.Logic
import Chip.DivDigit

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the operations of the base set that one step of the machine covers -/
def baseOps : List ℕ := [uILLEGAL, uLUI, uAUIPC, uADDI, uSLTI, uSLTIU, uXORI, uORI, uANDI, uSLLI, uSRLI, uSRAI, uADD, uSUB, uSLL, uSLT, uSLTU, uXOR, uSRL,
  uSRA, uOR, uAND, uLB, uLH, uLW, uLBU, uLHU, uSB, uSH, uSW, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU, uJAL, uJALR, uEBREAK, uFENCE,
  uECALL]

theorem baseOps_ok : ∀ u ∈ baseOps, u < 59 ∧ uCode u = u ∧ u ≠ uBLD ∧ u ≠ uBSCAN ∧ u ∉ opsMUL ∧ u ∉ [uREM, uREMU] ∧ u ∉ opsZBA := by
  decide

/-- One position of a run at place `j` of the record that starts in state `s`: what the attention parts and the first two feed-forward parts deliver.
The registers and memories are those of `s`, because only the last token of a record changes them.  A memory read that the instruction does not
ask for may give anything, as long as it is bits (bytes for the read-only data). -/
structure PosIn (σ : Val) (E : M.Env) (s : M.State) (j : ℕ) : Prop where
  one : σ 0 = 1
  e8 : Eqns σ nodes8
  e10 : Eqns σ nodes10
  e12 : Eqns σ nodes12
  e14 : Eqns σ nodes14
  e16 : Eqns σ nodes16
  e18 : Eqns σ nodes18
  e20 : Eqns σ nodes20
  /-- the machine writes the next token -/
  own : σ ownerId = 1
  /-- the counters: instructions since the last jump, place in the record, tokens since the last digit of a quotient -/
  full : σ (cntId 62) = B (s.n = 63)
  j : ∀ m, m < 66 → σ (jtId m) = B (m < j)
  v : ∀ m, m < 3 → Bool01 σ (dim (vtId m))
  jbin : ∀ i, i < 7 → Bool01 σ (dim (jbinId i))
  /-- the word index and the instruction word -/
  w : Bits σ (d1 wId) 16 s.pc
  rom : ∀ k, k < 4 → ev σ (romB k) = (M.byte (E.rom s.pc) k : ℚ)
  op : M.opOf (E.rom s.pc) ∈ baseOps
  /-- the three registers that are read -/
  regA : Bits σ A 32 (s.get (M.rs1Of (E.rom s.pc))).toNat
  regB : Bits σ Bf 32 (s.get (M.rs2Of (E.rom s.pc))).toNat
  regC : Bits σ C 32 (s.get (M.rdOf (E.rom s.pc))).toNat
  /-- the working memory, the read-only data and the text buffer at the address `e` -/
  mem : ∀ e, Bits σ EA 32 e → e < 32768 → Bits σ mem 32 (s.ram (e / 4)).toNat
  mem1 : ∀ i, i < 32 → Bool01 σ (Chip.mem i)
  data : ∀ e, Bits σ EA 32 e → 131072 ≤ e → e < 262144 → ∀ k, k < 4 → ev σ (dromB k) = (M.byte (E.drom ((e - 131072) / 4)) k : ℚ)
  data1 : ∀ k, k < 4 → ∃ y : ℕ, y ≤ 255 ∧ ev σ (dromB k) = y
  text : ∀ e, Bits σ EA 32 e → 32768 ≤ e → e < 34816 → Bits σ tmem 32 (E.text ((e - 32768) / 4)).toNat
  text1 : ∀ i, i < 32 → Bool01 σ (tmem i)
  /-- the quotient register and the digit registers hold bits; the token itself is no digit, prints no byte and ends no run -/
  quo : ∀ i, i < 32 → Bool01 σ (Chip.quo i)
  dig : ∀ r b, r < 8 → b < 4 → Bool01 σ (digF 2 r b)
  dig1 : ∀ r b, r < 8 → b < 4 → Bool01 σ (digF 1 r b)
  digit : ∀ k, k < 8 → ev σ (kk k) = 0
  tok : ev σ isBYTE = 0 ∧ ev σ isHALT = 0 ∧ ev σ isTCC = 0
  byte1 : ∀ i, i < 9 → Bool01 σ (pBYTE i)
  carry1 : ∀ i, 4 ≤ i → i < 8 → Bool01 σ (pBD i)

namespace PosIn
variable {σ : Val} {E : M.Env} {s : M.State} {j : ℕ} (P : PosIn σ E s j)

/-- the instruction word -/
def word (E : M.Env) (s : M.State) : Word := E.rom s.pc
/-- the operation -/
def oper (E : M.Env) (s : M.State) : ℕ := M.opOf (word E s)
/-- the contents of the two source registers and the constant -/
def opA (E : M.Env) (s : M.State) : Word := s.get (M.rs1Of (word E s))
def opB (E : M.Env) (s : M.State) : Word := s.get (M.rs2Of (word E s))
def opC (E : M.Env) (s : M.State) : Word := M.immOf (word E s)

include P

theorem ok : oper E s < 59 ∧ uCode (oper E s) = oper E s ∧ oper E s ≠ uBLD ∧ oper E s ≠ uBSCAN ∧ oper E s ∉ opsMUL ∧ oper E s ∉ [uREM, uREMU] ∧
    oper E s ∉ opsZBA := baseOps_ok _ P.op
theorem mark : Mark σ (oper E s) := mark_word P.one P.e8 P.rom P.ok.1 P.ok.2.1.symm
theorem hA : Bits σ A 32 (opA E s).toNat := P.regA
theorem hB : Bits σ Bf 32 (opB E s).toNat := P.regB
theorem hC : Bits σ imm 32 (opC E s).toNat := imm_word P.one P.e8 P.rom

theorem romBits : ∀ k j, 1 ≤ k → k ≤ 3 → j < 8 → Bool01 σ (dim (rbId k j)) := fun k j h1 h2 h3 =>
  bool_of_B (by rw [ev_dim]; exact rb_val P.one P.e8 P.rom (fun k _ => byte_le _ k) k h1 (by omega) j h3)
theorem s0Bit : Bool01 σ (dim s0Id) := bool_of_B (by rw [ev_dim]; exact s0_val P.one P.e8 P.rom fun k _ => byte_le _ k)

/-- the main adder gives some number, and it is the address -/
theorem adder : ∃ r, r < 2 ^ 32 ∧ Bits σ rf 32 r ∧ Bits σ EA 32 r := by
  have m : ∀ x, x % 2 ^ 32 < 2 ^ 32 := fun x => Nat.mod_lt _ (by norm_num)
  have a := (opA E s).isLt
  have b := (opB E s).isLt
  have c := (opC E s).isLt
  obtain ⟨r, h1, h2⟩ : ∃ r, r < 2 ^ 32 ∧ Bits σ rf 32 r := by
    by_cases a1 : oper E s = uADD
    · have hm := P.mark; rw [a1] at hm
      exact ⟨_, m _, (adder_uADD P.one P.e10 P.e12 a b P.hA P.hB P.hC hm).1⟩
    by_cases a2 : oper E s ∈ opsADDI
    · exact ⟨_, m _, (adder_opsADDI P.one P.e10 P.e12 a c P.hA P.hB P.hC P.mark a2).1⟩
    by_cases a3 : oper E s ∈ opsSUB
    · exact ⟨_, m _, (adder_opsSUB P.one P.e10 P.e12 a b P.hA P.hB P.hC P.mark a3).1⟩
    by_cases a4 : oper E s ∈ opsSUBI
    · exact ⟨_, m _, (adder_opsSUBI P.one P.e10 P.e12 a c P.hA P.hB P.hC P.mark a4).1⟩
    · exact ⟨0, by norm_num, (adder_others P.one P.e10 P.e12 P.hA P.hB P.hC P.mark (by
        simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨a1, ⟨a2, a3⟩, a4⟩)).1⟩
  exact ⟨r, h1, h2, ea_bits h2 (ea_others P.one P.e10 P.e12 P.hA P.jbin P.mark P.ok.2.2.1 P.ok.2.2.2.1)⟩

/-- the address of loads, stores and JALR -/
theorem addr (hu : oper E s ∈ opsADDI) : Bits σ EA 32 (opA E s + opC E s).toNat := by
  rw [BitVec.toNat_add]
  exact ea_opsADDI P.one P.e10 P.e12 (opA E s).isLt (opC E s).isLt P.hA P.hB P.hC P.jbin P.mark hu

/-- the comparisons are 0 or 1 -/
theorem cmp : Bool01 σ (dim sltId) ∧ Bool01 σ (dim sltuId) := by
  have a := (opA E s).isLt
  have b := (opB E s).isLt
  have c := (opC E s).isLt
  by_cases a3 : oper E s ∈ opsSUB
  · obtain ⟨p, q, _⟩ := compare_opsSUB P.one P.e10 P.e12 P.e14 a b P.hA P.hB P.hC P.mark a3
    exact ⟨bool_of_B (by rw [ev_dim]; exact p), bool_of_B (by rw [ev_dim]; exact q)⟩
  by_cases a4 : oper E s ∈ opsSUBI
  · obtain ⟨p, q, _⟩ := compare_opsSUBI P.one P.e10 P.e12 P.e14 a c P.hA P.hB P.hC P.mark a4
    exact ⟨bool_of_B (by rw [ev_dim]; exact p), bool_of_B (by rw [ev_dim]; exact q)⟩
  · obtain ⟨p, q⟩ := compare_others P.one P.e10 P.e12 P.e14 a b c P.hA P.hB P.hC P.mark (by
      simp only [List.mem_append, not_or]; exact ⟨a3, a4⟩)
    exact ⟨Or.inl (by rw [ev_dim]; exact p), Or.inl (by rw [ev_dim]; exact q)⟩

/-- the bits of the read-only data are bits -/
theorem dataBits : ∀ i, i < 32 → Bool01 σ (dim (dbitId i)) := by
  intro i hi
  obtain ⟨y, hy, he⟩ := P.data1 (i / 8) (by omega)
  have := dbit_byte P.one P.e18 (k := i / 8) (by omega) he hy (i % 8) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  exact bool_of_B (by rw [ev_dim]; exact this)

/-- everything that the choice of the result reads is 0 or 1 -/
theorem valIn : ValIn σ (oper E s) := by
  obtain ⟨r, hr, hR, hE⟩ := P.adder
  obtain ⟨q, _, hQ⟩ := exists_bits σ Chip.quo 32 P.quo
  obtain ⟨m, _, hM⟩ := exists_bits σ Chip.mem 32 P.mem1
  have hs := sigma_bool P.one P.mark P.e10 P.hA P.hB
  have hSh := shift_bits P.one P.e12 P.e14 P.mark P.hA P.hB P.hC (opA E s).isLt
  have hLg := logic_bits P.one P.e12 P.mark P.hA P.hB P.hC
  have hMul := mulU_of P.one P.mark P.hA P.hB hQ
  exact
    { one := P.one, mark := P.mark, rom := P.romBits, s0 := P.s0Bit, w := P.w.bool'
      r := hR.bool', ea := fun i hi => hE.bool (by omega), logic := hLg.bool', shift := hSh.bool'
      load := (ld_bits P.one P.e14 P.e16 P.mark hE hr hM).bool'
      mul := fun i hi => Or.inl (by rw [ev_dim]; exact hMul.idle P.e10 P.e12 P.e14 P.e16 P.e18 hs P.ok.2.2.2.2.1 P.ok.2.2.2.2.2.1 i hi)
      zba := (zba_idle P.one P.e16 P.e18 hSh P.hB (by rw [ev_zbaF P.mark, B_false P.ok.2.2.2.2.2.2])).1.bool'
      data := P.dataBits, text := P.text1, quot := quot_bool P.one P.e12 hQ hs
      inRam := bool_of_B (by rw [ev_dim]; exact inRam_val P.one P.e14 hE hr)
      inDrom := bool_of_B (by rw [ev_dim]; exact inDrom_val P.one P.e14 hE hr)
      inText := bool_of_B (by rw [ev_dim]; exact inText_val P.one P.e14 hE hr)
      slt := P.cmp.1, sltu := P.cmp.2 }

/-- what selects a source, for the address `e` -/
theorem srcSees {e : ℕ} (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32) :
    SrcSees σ (oper E s) (decide (e < 32768)) (decide (131072 ≤ e ∧ e < 262144)) (decide (32768 ≤ e ∧ e < 34816)) (decide (e % 2 = 1)) (decide (e / 2 % 2 = 1)) :=
  { one := P.one, mark := P.mark
    ram := by rw [inRam_val P.one P.e14 he h32]; exact B_congr (by simp)
    data := by rw [inDrom_val P.one P.e14 he h32]; exact B_congr (by simp)
    text := by rw [inText_val P.one P.e14 he h32]; exact B_congr (by simp)
    e0 := by
      rw [he 0 (by norm_num)]; apply B_congr
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_true_eq, pow_zero, Nat.div_one]
    e1 := by
      rw [he 1 (by norm_num)]; apply B_congr
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_one] }

end PosIn

end Chip
