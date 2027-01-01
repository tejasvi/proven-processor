/-
Chip.RangeAll: at every position of a run every value of the circuit stays in the range that the table gives it, and some values are tied to each other: exclusive marks, and high digits
with their numbers.  These are the facts from which the check of the stored units shows that the layers compute in 16 bits what the exact circuit says.
-/
import Chip.RangeFront
import Chip.RangeTwenty
import Chip.Ranges

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the values by families -/

/-- a family of values that are whole numbers from 0 on: its first value, how many there are, and the largest number at each place -/
abbrev Fam := ℕ × ℕ × (ℕ → ℕ)

def one1 : ℕ → ℕ := fun _ => 1
def zero0 : ℕ → ℕ := fun _ => 0
def fams : List Fam :=
  [(1, 131, one1), (153, 2, one1), (156, 130, one1), (286, 16, one1), (305, 63, one1), (368, 66, one1), (434, 3, one1), (437, 3, one1), (441, 80, one1), (521, 33, one1),
   (554, 8, one1), (566, 59, fun i => if i = 3 ∨ 53 ≤ i then 0 else 1), (625, 1, one1), (626, 24, one1), (650, 93, one1), (743, 18, one1), (761, 128, one1),
   (889, 7, fun i => if i = 4 ∨ i = 5 then 0 else 1), (896, 128, zero0), (1024, 22, one1), (1046, 41, zero0), (1087, 64, one1), (1151, 8, one1), (1159, 1, fun _ => 135),
   (1160, 48, one1), (1208, 33, one1), (1241, 32, one1), (1273, 96, one1), (1369, 32, one1), (1401, 64, fun _ => 225), (1465, 17, fun i => if i < 16 then 15 else 2),
   (1482, 64, fun _ => 14), (1546, 4, one1), (1550, 32, carryMax), (1582, 96, one1), (1678, 65, one1), (1743, 32, one1), (1775, 32, one1), (1807, 8, one1), (1815, 33, one1),
   (1848, 8, one1), (1856, 4, one1), (1860, 112, Core.dpMax), (1972, 113, Core.himMax), (2085, 450, cmpMax), (2535, 32, one1), (2567, 48, one1), (2615, 33, one1), (2648, 24, one1),
   (2672, 17, one1), (2689, 32, one1), (2725, 32, one1), (2757, 32, one1), (2789, 3, one1), (2792, 32, one1), (2824, 5, zero0), (2829, 8, zero0), (2837, 32, one1),
   (2869, 3, one1), (2872, 2, one1), (2874, 4, one1), (2878, 2, one1), (2880, 1, one1), (2881, 34, one1), (2915, 3, one1), (2922, 32, one1)]

/-- the values that are no whole numbers from 0 on, or have a fixed value: the constant, the token's own code and its marker, the four counters, and the bytes as fractions -/
def special (v : ℕ) : Bool := Nat.beq v 0 || (Nat.ble 132 v && Nat.blt v 153) || Nat.beq v 155 || (Nat.ble 302 v && Nat.ble v 304) || Nat.beq v 440 ||
  (Nat.ble 562 v && Nat.blt v 566) || (Nat.ble 2721 v && Nat.blt v 2725) || (Nat.ble 2918 v && Nat.blt v 2922)

/-- the family has the value `v`, and its largest number is allowed by the range -/
def famB (v : ℕ) (r : Rng) (f : Fam) : Bool :=
  Nat.ble f.1 v && Nat.blt v (f.1 + f.2.1) && Nat.beq r.k 0 && decide (r.lo ≤ 0) && decide (((f.2.2 (v - f.1) : ℕ) : ℤ) ≤ r.hi)
def rngB (r : Rng) (lo hi : ℤ) (k : ℕ) : Bool := decide (r.lo = lo) && decide (r.hi = hi) && Nat.beq r.k k

/-- the kernel compares the families with the table -/
theorem cover : ((List.range 2954).all fun v => special v || fams.any (famB v (rgV v))) = true := by decide +kernel
theorem cover_special : rngB (rgV 0) 1 1 0 = true ∧ ((List.range 21).all fun i => rngB (rgV (132 + i)) (-128) 128 0) = true ∧ rngB (rgV 155) (-1) 0 0 = true ∧
    ([302, 303, 304, 440].all fun v => Nat.blt KM (rgV v).k) = true ∧
    ((List.range 4).all fun i => rngB (rgV (562 + i)) 0 255 8 && rngB (rgV (2721 + i)) 0 255 8 && rngB (rgV (2918 + i)) 0 255 8) = true := by decide +kernel

/-! ### all families together -/

namespace Core
variable {σ : Val} {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k)
include C

theorem uopBlock : Block σ 566 59 fun i => if i = 3 ∨ 53 ≤ i then 0 else 1 := by
  intro i hi
  beta_reduce
  split_ifs with h
  · refine ⟨0, le_rfl, ?_⟩
    rcases h with rfl | h
    · rw [C.uopOff.1]; simp
    · have := C.uopOff.2 (i - 53) (by omega)
      rw [show 619 + (i - 53) = 566 + i by omega] at this
      rw [this]; simp
  · exact (C.uopBits i hi).up
theorem lastBits : BitBlock σ 2869 3 ∧ BitBlock σ 2915 3 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    exacts [C.cmpBits.1, C.cmpBits.2, C.eqBit]
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    exacts [C.takenBit, C.jumpBit, Or.inr C.own]

end Core

theorem fams_ok {σ : Val} (S : Site σ) : ∀ f ∈ fams, Block σ f.1 f.2.1 f.2.2 := by
  obtain ⟨F, w, a, b, d, q, k, C⟩ := S
  obtain ⟨W, h17, hW⟩ := F.w1Bits
  have single : ∀ {v : ℕ}, Bit σ v → BitBlock σ v 1 := fun h i hi => by
    obtain rfl : i = 0 := by omega
    exact h
  have t1 : BitBlock σ 1 131 := fun i hi => F.tokBit (Or.inl (by omega))
  have t2 : BitBlock σ 153 2 := fun i hi => F.tokBit (Or.inr (by omega))
  have t3 : BitBlock σ 156 130 := fun i hi => F.tokBit (Or.inr (by omega))
  have hV : Bool01 σ isV := (F.tokBit (v := 1) (Or.inl (by norm_num))).bool
  have h13 : BitBlock σ 2922 32 := Block.of_bools F.half13 fun _ => rfl
  unfold fams
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨t1.up, t2.up, t3.up, F.anchorBits.up, F.cntBits.up, F.jtBits.up, F.vtBits.up, F.marks.up, F.captBits.up, F.wBlock.up, F.ndBits.up, C.uopBlock, (single C.s0Bit).up,
    C.rbBits.up, C.slotBits.up, (C.linkBits hW h17).up, C.regBits.up, F.jbinBlock, Block.zeros C.qrZero, C.nearBits.up, Block.zeros C.eaZero, C.digBits.up, C.readBits.up,
    C.prodBlock, C.addBits.up, C.rBits.up, C.logicBits.up, C.shiftOne.up, C.shiftBits.up, C.mpBlock, C.invBlock, C.mhiBlock, C.signBits.up, C.carryBlock, C.mulBits.up,
    C.mresBits.up, (C.sdBits hV).up, C.bpBits.up, C.nzaBits.up, C.ahiBits.up, C.nzbBits.up, C.firstBits.up, C.dpBlock, C.himBlock, C.cmpBlock, C.qsBits.up, C.zbaBits.up,
    C.zresBits.up, C.btBits.up, C.btgtBits.up, C.memBits.up, C.dataBits.up, C.textBits.up, C.insideBits.up, C.loadBits.up, Block.zeros C.nibZero, Block.zeros C.digitZero,
    C.mergeBits.up, C.lastBits.1.up, C.testBits.up, C.alignBits.up, C.stopBits.up, (single C.f7Bit).up, C.resBits.up, C.lastBits.2.up, h13.up⟩

/-! ### every value in its range -/

theorem ranged_int {y : ℚ} {r : Rng} (hk : r.k = 0) {z : ℤ} (h : y = z) (h1 : r.lo ≤ z) (h2 : z ≤ r.hi) : Ranged y r :=
  ⟨fun _ => ⟨z, by rw [hk, h]; simp, h1, h2⟩, fun hn => absurd (by rw [hk]; unfold KM; norm_num) hn⟩
theorem rngB_ok {r : Rng} {lo hi : ℤ} {k : ℕ} (h : rngB r lo hi k = true) : r.lo = lo ∧ r.hi = hi ∧ r.k = k := by
  unfold rngB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, Nat.eq_of_beq_eq_true h.2⟩
theorem ranged_byte {y : ℚ} {r : Rng} (hr : rngB r 0 255 8 = true) (h : ∃ z : ℕ, z ≤ 255 ∧ y = (z : ℚ) / 256) : Ranged y r := by
  obtain ⟨h1, h2, h3⟩ := rngB_ok hr
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨fun _ => ⟨z, by rw [h3]; norm_num, by rw [h1]; omega, by rw [h2]; omega⟩, fun hn => absurd (by rw [h3]; unfold KM; norm_num) hn⟩

/-- **Every value stays in its range**, at every position of a run at which the next token of a record is still to come. -/
theorem site_range {σ : Val} (S : Site σ) : ∀ v, v < 2954 → Ranged (σ v) (rgV v) := by
  intro v hv
  have hc := List.all_eq_true.mp cover v (List.mem_range.mpr hv)
  rw [Bool.or_eq_true] at hc
  rcases hc with hs | hf
  · obtain ⟨F, w, a, b, d, q, k, C⟩ := S
    obtain ⟨s0, s1, s2, s3, s4⟩ := cover_special
    have s1 := fun i hi => List.all_eq_true.mp s1 i (List.mem_range.mpr hi)
    have s4 := fun i hi => List.all_eq_true.mp s4 i (List.mem_range.mpr hi)
    have cnt : ∀ v, v = 302 ∨ v = 303 ∨ v = 304 ∨ v = 440 → Ranged (σ v) (rgV v) := by
      intro v h
      have : KM < (rgV v).k := by
        have := List.all_eq_true.mp s3 v (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h)
        simpa [Nat.blt_eq] using this
      exact ⟨fun hk => absurd hk (by omega), fun _ => F.counters h⟩
    unfold special at hs
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hs
    rcases hs with ((((((h | ⟨h1, h2⟩) | h) | ⟨h1, h2⟩) | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · obtain rfl := Nat.eq_of_beq_eq_true h
      obtain ⟨a1, a2, a3⟩ := rngB_ok s0
      exact ranged_int a3 (z := 1) (by rw [F.one]; simp) (by rw [a1]) (by rw [a2])
    · have h1 := Nat.le_of_ble_eq_true h1
      have h2 : v < 153 := by simpa [Nat.blt_eq] using h2
      obtain ⟨a1, a2, a3⟩ := rngB_ok (s1 (v - 132) (by omega))
      rw [show 132 + (v - 132) = v by omega] at a1 a2 a3
      rcases F.code h1 h2 with h | h
      · exact ranged_int a3 (z := 128) (by rw [h]; norm_num) (by rw [a1]; norm_num) (by rw [a2])
      · exact ranged_int a3 (z := -128) (by rw [h]; norm_num) (by rw [a1]) (by rw [a2]; norm_num)
    · obtain rfl := Nat.eq_of_beq_eq_true h
      obtain ⟨a1, a2, a3⟩ := rngB_ok s2
      exact ranged_int a3 (z := -1) (by rw [F.tau]; norm_num) (by rw [a1]) (by rw [a2]; norm_num)
    · have h1 := Nat.le_of_ble_eq_true h1
      have h2 := Nat.le_of_ble_eq_true h2
      exact cnt v (by omega)
    · exact cnt v (by have := Nat.eq_of_beq_eq_true h; omega)
    · have h1 := Nat.le_of_ble_eq_true h1
      have h2 : v < 566 := by simpa [Nat.blt_eq] using h2
      have r := s4 (v - 562) (by omega)
      simp only [Bool.and_eq_true] at r
      have := ranged_byte r.1.1 (C.romByte (v - 562) (by omega))
      rwa [show 562 + (v - 562) = v by omega] at this
    · have h1 := Nat.le_of_ble_eq_true h1
      have h2 : v < 2725 := by simpa [Nat.blt_eq] using h2
      have r := s4 (v - 2721) (by omega)
      simp only [Bool.and_eq_true] at r
      have := ranged_byte r.1.2 (C.dataByte (v - 2721) (by omega))
      rwa [show 2721 + (v - 2721) = v by omega] at this
    · have h1 := Nat.le_of_ble_eq_true h1
      have h2 : v < 2922 := by simpa [Nat.blt_eq] using h2
      have r := s4 (v - 2918) (by omega)
      simp only [Bool.and_eq_true] at r
      have := ranged_byte r.2 (F.half5 (v - 2918) (by omega))
      rwa [show 2918 + (v - 2918) = v by omega] at this
  · obtain ⟨f, hf, h⟩ := List.any_eq_true.mp hf
    unfold famB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 : v < f.1 + f.2.1 := by simpa [Nat.blt_eq] using h2
    obtain ⟨y, hy, e⟩ := fams_ok S f hf (v - f.1) (by omega)
    rw [show f.1 + (v - f.1) = v by omega] at e
    exact ranged_int (Nat.eq_of_beq_eq_true h3) (z := (y : ℤ)) (by rw [e]; simp) (by omega) (by omega)

/-! ### values that are tied to each other -/

/-- four bits of the divisor's size as a number, with the correction of a negative divisor in the lowest nibble -/
def nibOf (σ : Val) (b : ℕ) : ℚ := σ (1775 + 4 * b) + 2 * σ (1775 + 4 * b + 1) + 4 * σ (1775 + 4 * b + 2) + 8 * σ (1775 + 4 * b + 3) + if b = 0 then σ 1547 else 0

/-- What the check of the stored units uses beside the ranges: one operation mark is 1 and the others are 0; the same for the kinds of token; a product or a multiple less 16 times its
high digit is a digit; and one pair of numbers that cannot both be large. -/
structure Ties (σ : Val) : Prop where
  ops : ∃ u, ∀ v, v < 59 → σ (566 + v) = B (v = u)
  kinds : ∃ f, ∀ k, k < 20 → σ (k + 1) = B (k = f)
  product : ∀ i j, i < 8 → j < 8 → ∃ y : ℕ, y ≤ 15 ∧ σ (1401 + 8 * i + j) - 16 * σ (1482 + 8 * i + j) = y
  quotient : ∀ i j, i < 7 → j < 8 → ∃ y : ℕ, y ≤ 15 ∧ σ (1860 + 16 * i + 2 * j) - 16 * σ (1860 + 16 * i + 2 * j + 1) = y
  multiple1 : ∃ y : ℕ, y ≤ 15 ∧ nibOf σ 0 - 16 * σ 1972 = y
  multiple : ∀ m b, 2 ≤ m → m ≤ 15 → b < 8 → ∃ y : ℕ, y ≤ 15 ∧ m * nibOf σ b - 16 * σ (1973 + 8 * (m - 2) + b) = y
  pair : ∃ y : ℕ, y ≤ 15 ∧ σ 1473 + σ 1489 = y

namespace Core
variable {σ : Val} {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k)
include C

omit C in
theorem ev_bmF (j : ℕ) : ev σ (bmF j) = nibOf σ j := by
  have e : ev σ (nib (d1 bpId) j) = σ (1775 + 4 * j) + 2 * σ (1775 + 4 * j + 1) + 4 * σ (1775 + 4 * j + 2) + 8 * σ (1775 + 4 * j + 3) := by
    simp only [nib, row, fromBits, ev_append, ev_smul, ev_nil, d1, ev_dim, bpId, Nat.add_assoc]; push_cast; ring
  unfold bmF nibOf
  rw [ev_append, e]
  by_cases h : j = 0
  · subst h; rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, ev_dim, ite_eq_left rfl]; rfl
  · rw [beqF h, Bool.cond_false, ev_nil, ite_eq_right h]
theorem lowMultiple {m j : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hj : j < 8) (hx : m = 1 → j = 0) : ∃ y : ℕ, y ≤ 15 ∧ m * nibOf σ j - 16 * σ (himId m j) = y := by
  have h := C.divIn.lom h1 h2 hj
  have e : himF m j = dim (himId m j) := by
    unfold himF
    by_cases hm : m = 1
    · rw [hx hm, show Nat.blt 0 0 = false from rfl, Bool.and_false, Bool.cond_false]
    · rw [beqF hm, Bool.false_and, Bool.cond_false]
  unfold lomF at h
  rw [ev_append, ev_smul, ev_smul, e, ev_dim, ev_bmF] at h
  refine ⟨_, by omega, Eq.trans ?_ h⟩
  push_cast; ring

end Core

theorem site_ties {σ : Val} (S : Site σ) : Ties σ := by
  obtain ⟨F, w, a, b, d, q, k, C⟩ := S
  refine ⟨⟨_, C.uop⟩, ?_, fun i j hi hj => ?_, fun i j hi hj => ?_, ?_, fun m j h1 h2 hj => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := F.tok
    refine ⟨t.fam, fun k hk => ?_⟩
    rw [ht (k + 1) (by omega)]
    unfold Chip.feat
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact B_congr (by omega)
  · have e1 := C.mulU.inp.mp C.e10 i j hi hj
    have e2 := C.mulU.inp.mhi C.e10 C.e12 i j hi hj
    unfold mpId at e1; unfold mhiId at e2
    rw [e1, e2]
    generalize pr (if M.opOf w ∈ opsDIV then q.toNat else a.toNat) b.toNat i j = x
    refine ⟨x % 16, by omega, ?_⟩
    have : (x : ℚ) = 16 * (x / 16 : ℕ) + (x % 16 : ℕ) := by exact_mod_cast (Nat.div_add_mod x 16).symm
    linarith
  · have h := C.divIn.dlo (i := i) (j := j) hi hj
    unfold dloF at h
    rw [ev_append, ev_smul, ev_dim, ev_dim] at h
    unfold dpId dhiId at h
    refine ⟨_, by omega, Eq.trans ?_ h⟩
    rw [show 1860 + 16 * i + 2 * j + 1 = 1861 + 16 * i + 2 * j by omega]; push_cast; ring
  · obtain ⟨y, hy, h⟩ := C.lowMultiple (m := 1) (j := 0) le_rfl (by norm_num) (by norm_num) fun _ => rfl
    refine ⟨y, hy, Eq.trans ?_ h⟩
    rw [show himId 1 0 = 1972 from rfl]; push_cast; ring
  · obtain ⟨y, hy, h⟩ := C.lowMultiple (m := m) (j := j) (by omega) h2 hj fun h => by omega
    refine ⟨y, hy, Eq.trans ?_ h⟩
    rw [show himId m j = 1973 + 8 * (m - 2) + j by unfold himId; rw [beqF (by omega), Bool.cond_false]]
  · have e1 := C.mulU.cb C.e10 0 (by norm_num)
    have e2 := C.mulU.inp.mhi C.e10 C.e12 0 7 (by norm_num) (by norm_num)
    rw [show mcbId 0 = 1473 from rfl] at e1
    rw [show mhiId 0 7 = 1489 from rfl] at e2
    rw [e1, e2]
    refine ⟨cbN (M.opOf w) a.toNat b.toNat 0 + pr (if M.opOf w ∈ opsDIV then q.toNat else a.toNat) b.toNat 0 7 / 16, ?_, by push_cast; ring⟩
    unfold cbN
    split_ifs with h1 h2 h2
    · rw [h1.2] at h2; exact absurd h2 (by decide)
    · unfold pr
      have l := dg_lt b.toNat 7
      have := Nat.mul_le_mul_left (dg a.toNat 0) (show dg b.toNat 7 ≤ 15 by omega)
      have := dg_lt a.toNat 0
      omega
    · have := hi_le q.toNat b.toNat 0 7; omega
    · have := hi_le a.toNat b.toNat 0 7; omega

end Chip
