/-
Chip.Targets: two adders that serve single groups of operations, for all values: the sum of the shifted first register and the second
register (SH1ADD, SH2ADD, SH3ADD), and the target of a branch, the word index of the instruction plus the signed word offset.
-/
import Chip.Adder

open scoped BigOperators

namespace Chip

/-! ### an adder with one mode -/

/-- an adder whose digit sums are those of two numbers, with its literal on: the bits of the sum, and its carry -/
theorem plain_active {σ : Val} (h0 : σ 0 = 1) {base cout n : ℕ} {res : ℕ → ℕ} {f g : ℕ → Form} {l : Form}
    {forms : ℕ → List (Form × List Form)} (hforms : ∀ k, forms k = [(nib f k ++ nib g k, [l])])
    (h1 : ∀ k, k < n → Eqns σ (stage1 base forms 30 k)) (h2 : Eqns σ (stage2 base res cout n)) {x y : ℕ} (hx : x < 16 ^ n) (hy : y < 16 ^ n)
    (hf : Bits σ f (4 * n) x) (hg : Bits σ g (4 * n) y) (hl : ev σ l = 1) :
    (∀ i, i < 4 * n → σ (res i) = B ((x + y).testBit i = true)) ∧ σ cout = B (16 ^ n ≤ x + y) := by
  have key := adder_active30 h0 (s := fun k => hex x k + hex y k) le_rfl h1 h2 fun k hk => by
    rw [hforms]
    exact Sel.head (entry_plus hf hg (Or.inr hl) (by omega) le_rfl) (all_single hl) (ev_plus hf hg (by omega)) (Idle.nil _ _)
  have hn : ∑ k ∈ Finset.range n, (hex x k + hex y k) * 16 ^ k = x + y := num_plus hx hy
  simp only [hn] at key
  exact key

/-- the same adder with its literal off: every result bit and the carry are 0 -/
theorem plain_idle {σ : Val} (h0 : σ 0 = 1) {base cout n : ℕ} {res : ℕ → ℕ} {f g : ℕ → Form} {l : Form}
    {forms : ℕ → List (Form × List Form)} (hforms : ∀ k, forms k = [(nib f k ++ nib g k, [l])])
    (h1 : ∀ k, k < n → Eqns σ (stage1 base forms 30 k)) (h2 : Eqns σ (stage2 base res cout n)) {x y : ℕ}
    (hf : Bits σ f (4 * n) x) (hg : Bits σ g (4 * n) y) (hl : ev σ l = 0) : (∀ i, i < 4 * n → σ (res i) = 0) ∧ σ cout = 0 :=
  adder_idle h0 h1 h2 fun k hk => by
    rw [hforms]
    exact Idle.cons (entry_plus hf hg (Or.inl hl) (by omega) le_rfl) (not_all_single hl) (Idle.nil _ _)

/-! ### the sum of the shifted first register and the second register -/

theorem eqns_zba1 {σ : Val} (h : Eqns σ nodes16) : ∀ k, k < 8 → Eqns σ (stage1 zbaBase zbaForms 30 k) :=
  Eqns.cat.mp (h.of_mem fun x hx => by simp only [nodes16, List.mem_append, hx, true_or, or_true])

theorem eqns_zba2 {σ : Val} (h : Eqns σ nodes18) : Eqns σ (stage2 zbaBase zresId zcoutId 8) :=
  h.of_mem fun x hx => by simp only [nodes18, List.mem_append, hx, true_or, or_true]

/-- the operations SH1ADD, SH2ADD and SH3ADD -/
def opsZBA : List ℕ := [uSH1ADD, uSH2ADD, uSH3ADD]

theorem ev_zbaF {σ : Val} {u : ℕ} (h : Mark σ u) : ev σ zbaF = B (u ∈ opsZBA) := ev_anyOf h opsZBA (by decide) (by decide)

/-- with its mark: the sum of the shifter's output `x` and the second register `b` -/
theorem zba_active {σ : Val} (h0 : σ 0 = 1) (h16 : Eqns σ nodes16) (h18 : Eqns σ nodes18) {x b : ℕ} (hx : x < 2 ^ 32) (hb : b < 2 ^ 32)
    (hX : Bits σ (d1 shiftId) 32 x) (hB : Bits σ Bf 32 b) (e : ev σ zbaF = 1) :
    Bits σ (d1 zresId) 32 ((x + b) % 2 ^ 32) ∧ σ zcoutId = B (2 ^ 32 ≤ x + b) := by
  have key := plain_active h0 (n := 8) (f := d1 shiftId) (g := Bf) (fun _ => rfl) (eqns_zba1 h16) (eqns_zba2 h18) hx hb hX hB e
  exact ⟨bits_mod fun i hi => by unfold d1; rw [ev_dim]; exact key.1 i (by omega), key.2⟩

/-- without its mark: every bit of the result and the carry are 0 -/
theorem zba_idle {σ : Val} (h0 : σ 0 = 1) (h16 : Eqns σ nodes16) (h18 : Eqns σ nodes18) {x b : ℕ}
    (hX : Bits σ (d1 shiftId) 32 x) (hB : Bits σ Bf 32 b) (e : ev σ zbaF = 0) : Bits σ (d1 zresId) 32 0 ∧ σ zcoutId = 0 := by
  have key := plain_idle h0 (n := 8) (f := d1 shiftId) (g := Bf) (fun _ => rfl) (eqns_zba1 h16) (eqns_zba2 h18) hX hB e
  exact ⟨bits_zero fun i hi => by unfold d1; rw [ev_dim]; exact key.1 i (by omega), key.2⟩

/-- the same for one operation -/
theorem zba_ops {σ : Val} (h0 : σ 0 = 1) (h16 : Eqns σ nodes16) (h18 : Eqns σ nodes18) {u x b : ℕ} (hx : x < 2 ^ 32) (hb : b < 2 ^ 32)
    (hX : Bits σ (d1 shiftId) 32 x) (hB : Bits σ Bf 32 b) (hm : Mark σ u) :
    Bits σ (d1 zresId) 32 (if u ∈ opsZBA then (x + b) % 2 ^ 32 else 0) := by
  by_cases hu : u ∈ opsZBA
  · rw [ite_eq_left hu]; exact (zba_active h0 h16 h18 hx hb hX hB (by rw [ev_zbaF hm, B_true hu])).1
  · rw [ite_eq_right hu]; exact (zba_idle h0 h16 h18 hX hB (by rw [ev_zbaF hm, B_false hu])).1

/-! ### the target of a branch -/

theorem eqns_bt1 {σ : Val} (h : Eqns σ nodes14) : ∀ k, k < 4 → Eqns σ (stage1 btBase btForms 30 k) :=
  Eqns.cat.mp (h.of_mem fun x hx => by simp only [nodes14, List.mem_append, hx, true_or, or_true])

theorem eqns_bt2 {σ : Val} (h : Eqns σ nodes16) : Eqns σ (stage2 btBase btgtId btcoutId 4) :=
  h.of_mem fun x hx => by simp only [nodes16, List.mem_append, hx, true_or, or_true]

/-- the six branches -/
def opsBR : List ℕ := [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]

theorem ev_branches {σ : Val} {u : ℕ} (h : Mark σ u) : ev σ branches = B (u ∈ opsBR) := ev_anyOf h opsBR (by decide) (by decide)

/-- with its mark: the word index `w` plus the offset `o`, both 16 bits, modulo 2^16 -/
theorem btgt_active {σ : Val} (h0 : σ 0 = 1) (h14 : Eqns σ nodes14) (h16 : Eqns σ nodes16) {w o : ℕ} (hw : w < 2 ^ 16) (ho : o < 2 ^ 16)
    (hW : Bits σ (d1 wId) 16 w) (hO : Bits σ boff 16 o) (e : ev σ branches = 1) :
    Bits σ (d1 btgtId) 16 ((w + o) % 2 ^ 16) ∧ σ btcoutId = B (2 ^ 16 ≤ w + o) := by
  have key := plain_active h0 (n := 4) (f := d1 wId) (g := boff) (fun _ => rfl) (eqns_bt1 h14) (eqns_bt2 h16) hw ho hW hO e
  exact ⟨bits_mod fun i hi => by unfold d1; rw [ev_dim]; exact key.1 i (by omega), key.2⟩

/-- without its mark: every bit of the target and the carry are 0 -/
theorem btgt_idle {σ : Val} (h0 : σ 0 = 1) (h14 : Eqns σ nodes14) (h16 : Eqns σ nodes16) {w o : ℕ}
    (hW : Bits σ (d1 wId) 16 w) (hO : Bits σ boff 16 o) (e : ev σ branches = 0) : Bits σ (d1 btgtId) 16 0 ∧ σ btcoutId = 0 := by
  have key := plain_idle h0 (n := 4) (f := d1 wId) (g := boff) (fun _ => rfl) (eqns_bt1 h14) (eqns_bt2 h16) hW hO e
  exact ⟨bits_zero fun i hi => by unfold d1; rw [ev_dim]; exact key.1 i (by omega), key.2⟩

/-! ### constants that are extended with their sign -/

/-- a row of forms that repeats its form `m - 1` from place `m` on holds the sign extension of its lowest `m` bits -/
theorem bits_signExtend {σ : Val} {f : ℕ → Form} {m : ℕ} (hm : 0 < m) (hf : ∀ i, m ≤ i → f i = f (m - 1)) {x : BitVec m}
    (h : Bits σ f m x.toNat) (n : ℕ) : Bits σ f n (x.signExtend n).toNat := by
  intro i hi
  have e : (x.signExtend n).toNat.testBit i = if i < m then x.toNat.testBit i else x.toNat.testBit (m - 1) := by
    rw [BitVec.testBit_toNat, BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and]
    split_ifs with hh
    · rw [BitVec.testBit_toNat]
    · rw [BitVec.testBit_toNat, BitVec.msb_eq_getLsbD_last]
  by_cases hh : i < m
  · rw [ite_eq_left hh] at e; rw [h i hh, e]
  · rw [ite_eq_right hh] at e; rw [hf i (by omega), h (m - 1) (by omega), e]

/-- from place 10 on the word offset of a branch repeats its sign bit -/
theorem boff_top (i : ℕ) (hi : 11 ≤ i) : boff i = boff 10 := by
  have h1 : Nat.blt i 5 = false := by cases h : Nat.blt i 5 <;> [rfl; (rw [Nat.blt_eq] at h; omega)]
  have h2 : Nat.blt i 11 = false := by cases h : Nat.blt i 11 <;> [rfl; (rw [Nat.blt_eq] at h; omega)]
  unfold boff; rw [h1, h2]; rfl

/-- from place 11 on the constant of an instruction repeats its sign bit -/
theorem imm_top (i : ℕ) (hi : 12 ≤ i) : imm i = imm 11 := by
  have h1 : Nat.blt i 5 = false := by cases h : Nat.blt i 5 <;> [rfl; (rw [Nat.blt_eq] at h; omega)]
  have h2 : Nat.blt i 12 = false := by cases h : Nat.blt i 12 <;> [rfl; (rw [Nat.blt_eq] at h; omega)]
  unfold imm; rw [h1, h2]; rfl

/-- the word offset of a branch: eleven bits, extended with their sign -/
theorem boff_bits {σ : Val} {x : BitVec 11} (h : Bits σ boff 11 x.toNat) (n : ℕ) : Bits σ boff n (x.signExtend n).toNat :=
  bits_signExtend (by norm_num) (fun i hi => boff_top i hi) h n

/-- the constant of an instruction: twelve bits, extended with their sign -/
theorem imm_bits {σ : Val} {x : BitVec 12} (h : Bits σ imm 12 x.toNat) (n : ℕ) : Bits σ imm n (x.signExtend n).toNat :=
  bits_signExtend (by norm_num) (fun i hi => imm_top i hi) h n

/-- the target of a branch on words: the index of the instruction plus the signed offset; 0 for an operation that is not a branch -/
theorem word_btgt {σ : Val} (h0 : σ 0 = 1) (h14 : Eqns σ nodes14) (h16 : Eqns σ nodes16) {w : BitVec 16} {o : BitVec 11} {u : ℕ}
    (hW : Bits σ (d1 wId) 16 w.toNat) (hO : Bits σ boff 11 o.toNat) (hm : Mark σ u) :
    Bits σ (d1 btgtId) 16 (if u ∈ opsBR then w + o.signExtend 16 else 0#16).toNat := by
  have hO' := boff_bits hO 16
  by_cases hu : u ∈ opsBR
  · rw [ite_eq_left hu, BitVec.toNat_add]
    exact (btgt_active h0 h14 h16 w.isLt (o.signExtend 16).isLt hW hO' (by rw [ev_branches hm, B_true hu])).1
  · rw [ite_eq_right hu]; exact (btgt_idle h0 h14 h16 hW hO' (by rw [ev_branches hm, B_false hu])).1

/-- the shifted sum on words; 0 for an operation other than SH1ADD, SH2ADD, SH3ADD -/
theorem word_zba {σ : Val} (h0 : σ 0 = 1) (h16 : Eqns σ nodes16) (h18 : Eqns σ nodes18) {x b : BitVec 32} {u : ℕ}
    (hX : Bits σ (d1 shiftId) 32 x.toNat) (hB : Bits σ Bf 32 b.toNat) (hm : Mark σ u) :
    Bits σ (d1 zresId) 32 (if u ∈ opsZBA then x + b else 0#32).toNat := by
  have key := zba_ops h0 h16 h18 x.isLt b.isLt hX hB hm
  by_cases hu : u ∈ opsZBA
  · rw [ite_eq_left hu] at key ⊢; rw [BitVec.toNat_add]; exact key
  · rw [ite_eq_right hu] at key ⊢; exact key

end Chip
