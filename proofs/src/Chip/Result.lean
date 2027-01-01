/-
Chip.Result: the result of an instruction and its size.  Exactly one of the 38 sources is active; the 32 result values are its bits, and two marks
say whether the result, read as a signed number, fits into 15 and into 30 bits.
-/
import Chip.Pick
import Chip.Choice
import Chip.Fetch
import Chip.Loads
import Chip.Shift

open scoped BigOperators

namespace Chip

/-! ### sums over a list with one active entry -/

theorem evS_all0 {α : Type} {σ : Val} (g : α → List U) (L : List α) (h : ∀ y ∈ L, evS σ (g y) = 0) :
    evS σ (L.foldr (fun x acc => g x ++ acc) []) = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons, evS_append, h a List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy), add_zero]

theorem evS_one {α : Type} {σ : Val} (g : α → List U) (L : List α) {k : ℕ} {x : α} (hx : L[k]? = some x)
    (h : ∀ j y, L[j]? = some y → j ≠ k → evS σ (g y) = 0) : evS σ (L.foldr (fun x acc => g x ++ acc) []) = evS σ (g x) := by
  induction L generalizing k with
  | nil => simp at hx
  | cons a L ih =>
    rw [List.foldr_cons, evS_append]
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      rw [evS_all0 g L, add_zero]
      intro y hy
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hy
      exact h (j + 1) y (by rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hj, e]) (by omega)
    | succ k =>
      rw [h 0 a (by simp) (by omega), zero_add]
      exact ih (by simpa using hx) fun j y hj hne => h (j + 1) y (by simpa using hj) (by omega)

/-! ### size of a result -/

/-- as a signed 32-bit number `v` fits into `lo + 1` bits: all bits from `lo` on are equal -/
def Fits (lo v : ℕ) : Prop := v / 2 ^ lo = 0 ∨ v / 2 ^ lo = 2 ^ (32 - lo) - 1
instance (lo v : ℕ) : Decidable (Fits lo v) := by unfold Fits; infer_instance

/-- … that is, `v` is the sign extension of its lowest `n` bits -/
theorem fits_iff {n : ℕ} (h1 : 0 < n) (h2 : n ≤ 32) (v : BitVec 32) : (v.setWidth n).signExtend 32 = v ↔ Fits (n - 1) v.toNat := by
  have hb : ∀ i, i < 32 → ((v.setWidth n).signExtend 32).getLsbD i = v.getLsbD (min i (n - 1)) := by
    intro i hi
    rw [BitVec.getLsbD_signExtend]
    by_cases h : i < n
    · rw [Nat.min_eq_left (by omega)]; simp [h, hi]
    · rw [Nat.min_eq_right (by omega), BitVec.msb_eq_getLsbD_last]; simp [h, hi, h1]
  have hv : v.toNat < 2 ^ 32 := v.isLt
  have tb : ∀ i, v.getLsbD i = v.toNat.testBit i := fun i => rfl
  constructor
  · intro e
    have hx : ∀ i, (v.toNat / 2 ^ (n - 1)).testBit i = (decide (i < 32 - (n - 1)) && v.toNat.testBit (n - 1)) := by
      intro i
      rw [Nat.testBit_div_two_pow]
      by_cases hi : i < 32 - (n - 1)
      · have := hb (i + (n - 1)) (by omega)
        rw [e, Nat.min_eq_right (by omega), tb, tb] at this
        rw [this]; simp [hi]
      · rw [Says.testBit_high hv (by omega)]; simp [hi]
    cases ht : v.toNat.testBit (n - 1)
    · left; apply Nat.eq_of_testBit_eq; intro i; rw [hx, ht]; simp
    · right; apply Nat.eq_of_testBit_eq; intro i; rw [hx, ht, Nat.testBit_two_pow_sub_one]; simp
  · intro h
    have hx : ∀ i, n - 1 ≤ i → i < 32 → v.toNat.testBit i = v.toNat.testBit (n - 1) := by
      have go : ∀ i, n - 1 ≤ i → i < 32 → v.toNat.testBit i = decide (v.toNat / 2 ^ (n - 1) ≠ 0) := by
        intro i h3 h4
        have e : v.toNat.testBit i = (v.toNat / 2 ^ (n - 1)).testBit (i - (n - 1)) := by
          rw [Nat.testBit_div_two_pow]; congr 1; omega
        have p : 1 < 2 ^ (32 - (n - 1)) := Nat.one_lt_two_pow (by omega)
        rcases h with h | h
        · rw [e, h]; simp
        · rw [e, h, Nat.testBit_two_pow_sub_one]
          have : 2 ^ (32 - (n - 1)) - 1 ≠ 0 := by omega
          simp [this]; omega
      intro i h3 h4
      rw [go i h3 h4, go (n - 1) le_rfl (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hb i hi, tb, tb]
    by_cases h : i < n
    · rw [Nat.min_eq_left (by omega)]
    · rw [Nat.min_eq_right (by omega), hx i (by omega) hi]

/-! ### every source holds bits -/

/-- the literals of a source are numbers that a gate can work with, and its 32 forms are 0 or 1 -/
def SrcBit (σ : Val) (x : Src) : Prop := (∀ f ∈ x.1, Lit (ev σ f)) ∧ ∀ i, i < 32 → Bool01 σ (x.2 i)

section
variable {σ : Val} {u : ℕ}

theorem ValIn.roBits (h : ValIn σ u) {f : ℕ → Form} (hf : ∀ i, i < 32 → Bool01 σ (f i)) {ins : ℕ} (hi : Bool01 σ (dim ins)) :
    ∀ x ∈ Chip.roLoads f ins, SrcBit σ x := by
  intro x hx
  refine ⟨(h.roLoads hf hi x hx).1, ?_⟩
  unfold Chip.roLoads at hx
  obtain ⟨k, hk, hx⟩ := (mem_cat 4).mp hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact fun i _ => ext_bool hf (8 * k) 8 none (by omega) (by simp) i
    · exact fun i _ => ext_bool hf (8 * k) 8 (some (8 * k + 7)) (by omega) (by simp; omega) i
  · cases hb : Nat.beq (k % 2) 0
    · rw [hb] at hx; simp at hx
    · rw [hb, Bool.cond_true] at hx
      have he := Nat.eq_of_beq_eq_true hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fun i _ => ext_bool hf (8 * k) 16 none (by omega) (by simp) i
      · exact fun i _ => ext_bool hf (8 * k) 16 (some (8 * k + 15)) (by omega) (by simp; omega) i

theorem ValIn.bits (h : ValIn σ u) : ∀ x ∈ srcs, SrcBit σ x := by
  intro x hx
  refine ⟨(h.lit.src x hx).1, ?_⟩
  unfold srcs at hx
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.r
    · exact fun i hi => cond_bool _ (fun _ => Bool01.nil) fun hh => h.upper _ (by omega)
    · exact fun i hi => cond_bool _ (fun _ => Bool01.nil) fun hh =>
        cond_bool _ (fun h2 => h.w _ (by have := blt_true h2; omega)) fun h2 => h.upper _ (by omega)
    · exact fun i hi => cond_bool _ (fun _ => Or.inr (by rw [ev_cst σ h.one]; norm_num)) fun _ => Bool01.nil
    · exact h.logic
    · exact h.shift
    · exact h.load
    · exact fun i hi => h.mul i (by omega)
    · exact fun i hi => h.mul (i + 32) (by omega)
    · exact h.zba
    · exact h.data
  · exact (h.roBits h.data h.inDrom x hx).2
  · rw [List.mem_singleton.mp hx]; exact h.text
  · exact (h.roBits h.text h.inText x hx).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h.quot
    · exact fun i hi => h.mul i (by omega)

end

/-! ### one active source -/

/-- the result values hold `v`, and the two marks say whether it fits into 15 and 30 bits -/
structure Res (σ : Val) (v : ℕ) : Prop where
  lt : v < 2 ^ 32
  val : Bits σ (d1 valId) 32 v
  s15 : σ fits15Id = B (Fits 14 v)
  s30 : σ fits30Id = B (Fits 29 v)

section
variable {σ : Val} {u : ℕ} (h : ValIn σ u) (E : Eqns σ nodes20)

/-- the units that ask of one source whether its bits from `lo` on are all 1 or all 0 -/
def fitsG (lo : ℕ) (x : Src) : List U := tAnd (x.1 ++ row x.2 lo (32 - lo)) ++ tAnd (x.1 ++ nots x.2 lo (32 - lo))

theorem fitsU_eq (lo : ℕ) : fitsU lo = srcs.foldr (fun x acc => fitsG lo x ++ acc) [] ++ tAnd [sltish ++ sltuish] := rfl

include E in
theorem fits_eqn : σ fits15Id = evS σ (fitsU 14) / 2 ∧ σ fits30Id = evS σ (fitsU 29) / 2 := by
  constructor
  · exact Says.eqns_get E (by unfold nodes20; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or]))
  · exact Says.eqns_get E (by unfold nodes20; exact List.mem_append_right _ (by simp only [List.mem_cons, true_or, or_true]))

/-- a source that is not selected adds nothing -/
theorem evS_fits0 (h0 : σ 0 = 1) (lo : ℕ) (hlo : lo < 32) {x : Src} (hx : SrcBit σ x) (hn : ¬All σ x.1) : evS σ (fitsG lo x) = 0 := by
  have l1 : ∀ f ∈ x.1 ++ row x.2 lo (32 - lo), Lit (ev σ f) := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hx.1 f hf
    · obtain ⟨i, hi, rfl⟩ := (mem_row _ _).mp hf; exact (hx.2 _ (by omega)).lit
  have l2 : ∀ f ∈ x.1 ++ nots x.2 lo (32 - lo), Lit (ev σ f) := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hx.1 f hf
    · obtain ⟨i, hi, rfl⟩ := (mem_row _ _).mp hf; exact ((hx.2 _ (by omega)).neg h0).lit
  unfold fitsG
  rw [evS_append, evS_tAnd σ h0 _ _ _ l1, evS_tAnd σ h0 _ _ _ l2, B_false fun h => hn ((all_append σ _ _).mp h).1,
    B_false fun h => hn ((all_append σ _ _).mp h).1]
  ring

/-- the selected source -/
theorem evS_fits1 (h0 : σ 0 = 1) (lo : ℕ) (hlo : lo < 32) {x : Src} (hx : SrcBit σ x) (ha : All σ x.1) {v : ℕ} (hv : v < 2 ^ 32) (hb : Bits σ x.2 32 v) :
    evS σ (fitsG lo x) = 2 * B (Fits lo v) := by
  have s1 : Says σ x.1 True := ⟨hx.1, ⟨fun _ => trivial, fun _ => ha⟩⟩
  have lt : v / 2 ^ lo < 2 ^ (32 - lo) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 32 - lo + lo = 32 by omega]; exact hv
  have p : 1 < 2 ^ (32 - lo) := Nat.one_lt_two_pow (by omega)
  unfold fitsG
  rw [evS_append, Says.gate h0 (.append s1 (Says.ones hb lo (32 - lo) (by omega))), Says.gate h0 (.append s1 (.nots h0 hb lo (32 - lo) (by omega)))]
  rw [Nat.mod_eq_of_lt lt]
  unfold Fits
  by_cases b : v / 2 ^ lo = 0
  · have c : ¬v / 2 ^ lo = 2 ^ (32 - lo) - 1 := by omega
    rw [b] at c; simp [B, b, c]
  · by_cases c : v / 2 ^ lo = 2 ^ (32 - lo) - 1
    · have d : ¬2 ^ (32 - lo) - 1 = 0 := by omega
      simp [B, c, d]
    · simp [B, b, c]

theorem slt_off (hM : Mark σ u) (hu : u ∉ [uSLT, uSLTI, uSLTU, uSLTIU]) : ev σ (sltish ++ sltuish) = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
  unfold sltish sltuish
  rw [ev_append, ev_anyOf hM _ (by decide) (by decide), ev_anyOf hM _ (by decide) (by decide), B_false (by simp; omega), B_false (by simp; omega)]; ring

include h E

/-- exactly one source is selected: the result is its number -/
theorem res_active (hu : u ∉ [uSLT, uSLTI, uSLTU, uSLTIU]) {k : ℕ} {x : Src} (hx : srcs[k]? = some x) (h1 : All σ x.1)
    (h2 : ∀ j y, srcs[j]? = some y → j ≠ k → ¬All σ y.1) {v : ℕ} (hv : v < 2 ^ 32) (hb : Bits σ x.2 32 v) : Res σ v := by
  have h0 := h.one
  have hB := h.bits
  have hV := h.lit
  have mem : ∀ {j y}, srcs[j]? = some y → y ∈ srcs := fun h => List.mem_of_getElem? h
  have off : evS σ (tAnd [sltish ++ sltuish]) = 0 := by
    rw [Says.gate h0 (.one (p := False) (by rw [slt_off h.mark hu, B_false id])), B_false id]; ring
  have fit : ∀ lo, lo < 32 → evS σ (fitsU lo) = 2 * B (Fits lo v) := by
    intro lo hlo
    rw [fitsU_eq, evS_append, off, add_zero, evS_one (fitsG lo) srcs hx fun j y hj hne => evS_fits0 h0 lo hlo (hB y (mem hj)) (h2 j y hj hne)]
    exact evS_fits1 h0 lo hlo (hB x (mem hx)) h1 hv hb
  obtain ⟨e1, e2⟩ := fits_eqn E
  refine ⟨hv, fun i hi => ?_, by rw [e1, fit 14 (by norm_num)]; ring, by rw [e2, fit 29 (by norm_num)]; ring⟩
  rw [d1, ev_dim, val_eqn E i hi, valU_eq, evS_append, slt_idle σ h0 h.mark hV hu, add_zero,
    evS_one (srcU i) srcs hx fun j y hj hne => by
      rw [evS_srcU σ h0 i hi y (hV.src y (mem hj)), B_false fun hh => h2 j y hj hne hh.2, mul_zero],
    evS_srcU σ h0 i hi x (hV.src x (mem hx)), hb i hi]
  have : B (B (v.testBit i = true) = 1 ∧ All σ x.1) = B (v.testBit i = true) := B_congr (by rw [B_eq_one]; simp [h1])
  rw [this]; ring

/-- no source is selected and the operation is no comparison: all result values are 0 -/
theorem res_none (hu : u ∉ [uSLT, uSLTI, uSLTU, uSLTIU]) (h2 : ∀ y ∈ srcs, ¬All σ y.1) :
    (∀ i, i < 32 → σ (valId i) = 0) ∧ σ fits15Id = 0 ∧ σ fits30Id = 0 := by
  have h0 := h.one
  have hB := h.bits
  have hV := h.lit
  have off : evS σ (tAnd [sltish ++ sltuish]) = 0 := by
    rw [Says.gate h0 (.one (p := False) (by rw [slt_off h.mark hu, B_false id])), B_false id]; ring
  have fit : ∀ lo, lo < 32 → evS σ (fitsU lo) = 0 := by
    intro lo hlo
    rw [fitsU_eq, evS_append, off, add_zero, evS_all0 (fitsG lo) srcs fun y hy => evS_fits0 h0 lo hlo (hB y hy) (h2 y hy)]
  obtain ⟨e1, e2⟩ := fits_eqn E
  refine ⟨fun i hi => ?_, by rw [e1, fit 14 (by norm_num)]; ring, by rw [e2, fit 29 (by norm_num)]; ring⟩
  rw [val_eqn E i hi, valU_eq, evS_append, slt_idle σ h0 h.mark hV hu, add_zero,
    evS_all0 (srcU i) srcs fun y hy => by rw [evS_srcU σ h0 i hi y (hV.src y hy), B_false fun hh => h2 y hy hh.2, mul_zero]]
  ring

/-- a comparison: the result is 0 or 1 -/
theorem res_slt (hu : u ∈ [uSLT, uSLTI, uSLTU, uSLTIU]) (h2 : ∀ y ∈ srcs, ¬All σ y.1) {t : Prop} [Decidable t]
    (ht : (if u = uSLT ∨ u = uSLTI then σ sltId else σ sltuId) = B t) : Res σ (if t then 1 else 0) := by
  have h0 := h.one
  have hB := h.bits
  have hV := h.lit
  have on : ev σ (sltish ++ sltuish) = B True := by
    unfold sltish sltuish
    rw [ev_append, ev_anyOf h.mark _ (by decide) (by decide), ev_anyOf h.mark _ (by decide) (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp [B, uSLT, uSLTI, uSLTU, uSLTIU]
  have fit : ∀ lo, lo < 32 → evS σ (fitsU lo) = 2 := by
    intro lo hlo
    rw [fitsU_eq, evS_append, evS_all0 (fitsG lo) srcs fun y hy => evS_fits0 h0 lo hlo (hB y hy) (h2 y hy), Says.gate h0 (.one on), B_true trivial]
    push_cast; ring
  have small : ∀ lo, 0 < lo → Fits lo (if t then 1 else 0) := by
    intro lo hlo
    left
    have p : 1 < 2 ^ lo := Nat.one_lt_two_pow (by omega)
    apply Nat.div_eq_of_lt
    split_ifs <;> omega
  obtain ⟨e1, e2⟩ := fits_eqn E
  refine ⟨by split_ifs <;> norm_num, fun i hi => ?_, by rw [e1, fit 14 (by norm_num), B_true (small 14 (by norm_num))]; norm_num,
    by rw [e2, fit 29 (by norm_num), B_true (small 29 (by norm_num))]; norm_num⟩
  rw [d1, ev_dim, val_of_slt h0 E h.mark hV hu i hi]
  apply B_congr
  have : (if u = uSLT ∨ u = uSLTI then σ sltId = 1 else σ sltuId = 1) ↔ t := by
    by_cases c : u = uSLT ∨ u = uSLTI
    · rw [ite_eq_left c] at ht ⊢; rw [ht, B_eq_one]
    · rw [ite_eq_right c] at ht ⊢; rw [ht, B_eq_one]
  rw [this]
  by_cases ht' : t
  · rw [ite_eq_left ht']
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · intro hb
      refine ⟨?_, ht'⟩
      by_contra hne
      have : (1 : ℕ).testBit i = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hne)
      rw [this] at hb; simp at hb
  · rw [ite_eq_right ht']; simp [ht']

end

end Chip
