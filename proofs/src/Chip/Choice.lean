/-
Chip.Choice: every number that the choice of the result reads is 0 or 1.
-/
import Chip.Val
import Chip.MulCols

open scoped BigOperators

namespace Chip

variable {σ : Val} {u a b q : ℕ}

theorem Bool01.nil : Bool01 σ [] := Or.inl rfl
theorem bool_of_B {f : Form} {p : Prop} [Decidable p] (h : ev σ f = B p) : Bool01 σ f := by
  unfold Bool01; rw [h]; by_cases hp : p
  · right; exact B_true hp
  · left; exact B_false hp
theorem Bits.bool' {f : ℕ → Form} {n x : ℕ} (h : Bits σ f n x) : ∀ i, i < n → Bool01 σ (f i) := fun _ hi => h.bool hi

/-- the numbers that the choice of the result reads: all of them are 0 or 1 -/
structure ValIn (σ : Val) (u : ℕ) : Prop where
  one : σ 0 = 1
  mark : Mark σ u
  rom : ∀ k j, 1 ≤ k → k ≤ 3 → j < 8 → Bool01 σ (dim (rbId k j))
  s0 : Bool01 σ (dim s0Id)
  w : ∀ i, i < 16 → Bool01 σ (dim (wId i))
  r : ∀ i, i < 32 → Bool01 σ (rf i)
  ea : ∀ i, i < 2 → Bool01 σ (EA i)
  logic : ∀ i, i < 32 → Bool01 σ (dim (logicId i))
  shift : ∀ i, i < 32 → Bool01 σ (dim (shiftId i))
  load : ∀ i, i < 32 → Bool01 σ (dim (ldId i))
  mul : ∀ i, i < 64 → Bool01 σ (dim (mresId i))
  zba : ∀ i, i < 32 → Bool01 σ (dim (zresId i))
  data : ∀ i, i < 32 → Bool01 σ (dim (dbitId i))
  text : ∀ i, i < 32 → Bool01 σ (tmem i)
  quot : ∀ i, i < 32 → Bool01 σ (dim (qsId i))
  inRam : Bool01 σ (dim inRamId)
  inDrom : Bool01 σ (dim inDromId)
  inText : Bool01 σ (dim inTextId)
  slt : Bool01 σ (dim sltId)
  sltu : Bool01 σ (dim sltuId)

theorem spare_bool (rom : ∀ k j, 1 ≤ k → k ≤ 3 → j < 8 → Bool01 σ (dim (rbId k j))) (s0 : Bool01 σ (dim s0Id)) (i : ℕ) (hi : i < 10) :
    Bool01 σ (spare i) := by
  unfold spare
  interval_cases i
  · exact s0
  · exact rom 1 0 (by omega) (by omega) (by omega)
  · exact rom 1 1 (by omega) (by omega) (by omega)
  · exact rom 1 2 (by omega) (by omega) (by omega)
  · exact rom 2 0 (by omega) (by omega) (by omega)
  · exact rom 2 1 (by omega) (by omega) (by omega)
  · exact rom 2 2 (by omega) (by omega) (by omega)
  · exact rom 3 0 (by omega) (by omega) (by omega)
  · exact rom 3 1 (by omega) (by omega) (by omega)
  · exact rom 3 2 (by omega) (by omega) (by omega)

theorem imm_bool (rom : ∀ k j, 1 ≤ k → k ≤ 3 → j < 8 → Bool01 σ (dim (rbId k j))) (s0 : Bool01 σ (dim s0Id)) (i : ℕ) :
    Bool01 σ (imm i) := by
  unfold imm slotRs2
  cases h1 : Nat.blt i 5
  · cases h2 : Nat.blt i 12
    · exact spare_bool rom s0 6 (by omega)
    · have : i < 12 := by simpa [Nat.blt_eq] using h2
      have : ¬i < 5 := by intro h; have : Nat.blt i 5 = true := by simpa [Nat.blt_eq] using h
                          rw [this] at h1; simp at h1
      exact spare_bool rom s0 (i - 5) (by omega)
  · have : i < 5 := by simpa [Nat.blt_eq] using h1
    exact rom 3 (i + 3) (by omega) (by omega) (by omega)

theorem ValIn.upper (h : ValIn σ u) (i : ℕ) (hi : i < 20) : Bool01 σ (upper i) := by
  unfold Chip.upper jtgt slotRs1 slotRs2
  cases h1 : Nat.blt i 5
  · have n5 : ¬i < 5 := by
      intro h; have : Nat.blt i 5 = true := by simpa [Nat.blt_eq] using h
      rw [this] at h1; simp at h1
    cases h2 : Nat.blt i 10
    · have n10 : ¬i < 10 := by
        intro h; have : Nat.blt i 10 = true := by simpa [Nat.blt_eq] using h
        rw [this] at h2; simp at h2
      exact spare_bool h.rom h.s0 (i - 10) (by omega)
    · have : i < 10 := by simpa [Nat.blt_eq] using h2
      exact h.rom 3 (i - 5 + 3) (by omega) (by omega) (by omega)
  · have : i < 5 := by simpa [Nat.blt_eq] using h1
    exact h.rom 2 (i + 3) (by omega) (by omega) (by omega)

theorem cond_bool (c : Bool) {f g : Form} (hf : c = true → Bool01 σ f) (hg : c = false → Bool01 σ g) : Bool01 σ (bif c then f else g) := by
  cases c
  · exact hg rfl
  · exact hf rfl
theorem blt_true {m n : ℕ} (h : Nat.blt m n = true) : m < n := by simpa [Nat.blt_eq] using h
theorem blt_false {m n : ℕ} (h : Nat.blt m n = false) : ¬m < n := by
  intro hh; have : Nat.blt m n = true := by simpa [Nat.blt_eq] using hh
  rw [this] at h; simp at h

theorem ValIn.lane (h : ValIn σ u) (v : ℕ) : ∀ f ∈ lane v, Lit (ev σ f) :=
  lit_litsOf σ h.one _ (by intro f hf; obtain ⟨t, ht, rfl⟩ := (mem_row _ _).mp hf; simpa using h.ea t ht) v

theorem ext_bool {f : ℕ → Form} (hf : ∀ i, i < 32 → Bool01 σ (f i)) (lo n : ℕ) (s : Option ℕ) (hl : lo + n ≤ 32) (hs : ∀ t ∈ s, t < 32) (i : ℕ) :
    Bool01 σ (ext f lo n s i) := by
  unfold ext
  refine cond_bool _ (fun h => hf _ (by have := blt_true h; omega)) fun _ => ?_
  cases s with
  | none => exact Bool01.nil
  | some t => exact hf t (hs t rfl)

theorem ValIn.roLoads (h : ValIn σ u) {f : ℕ → Form} (hf : ∀ i, i < 32 → Bool01 σ (f i)) {ins : ℕ} (hi : Bool01 σ (dim ins)) :
    ∀ x ∈ roLoads f ins, SrcLit σ x := by
  have key : ∀ (o k : ℕ) (g : ℕ → Form), o < 59 → (∀ i, i < 32 → Bool01 σ (g i)) → SrcLit σ ([uf o, dim ins] ++ Chip.lane k, g) := by
    intro o k g ho hg
    refine ⟨?_, fun i hi => (hg i hi).lit⟩
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact (h.mark.bool ho).lit
      · exact hi.lit
    · exact h.lane k l hl
  intro x hx
  unfold Chip.roLoads at hx
  obtain ⟨k, hk, hx⟩ := (mem_cat 4).mp hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact key _ _ _ (by decide) fun i _ => ext_bool hf _ _ _ (by omega) (by simp) i
    · exact key _ _ _ (by decide) fun i _ => ext_bool hf _ _ _ (by omega) (by simp; omega) i
  · cases hb : Nat.beq (k % 2) 0
    · rw [hb] at hx; simp at hx
    · rw [hb, Bool.cond_true] at hx
      have he := Nat.eq_of_beq_eq_true hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact key _ _ _ (by decide) fun i _ => ext_bool hf _ _ _ (by omega) (by simp) i
      · exact key _ _ _ (by decide) fun i _ => ext_bool hf _ _ _ (by omega) (by simp; omega) i

theorem ValIn.lit (h : ValIn σ u) : ValLit σ := by
  have one1 : ∀ (us : List ℕ) (g : ℕ → Form), us.Nodup → (∀ v ∈ us, v < 59) → (∀ i, i < 32 → Bool01 σ (g i)) → SrcLit σ ([anyOf us], g) := by
    intro us g hn hl hg
    refine ⟨?_, fun i hi => (hg i hi).lit⟩
    intro l hl'; rw [List.mem_singleton.mp hl']; exact (anyOf_bool h.mark us hn hl).lit
  have two : ∀ (us : List ℕ) (ins : ℕ) (g : ℕ → Form), us.Nodup → (∀ v ∈ us, v < 59) → Bool01 σ (dim ins) → (∀ i, i < 32 → Bool01 σ (g i)) →
      SrcLit σ ([anyOf us, dim ins], g) := by
    intro us ins g hn hl hi hg
    refine ⟨?_, fun i hi => (hg i hi).lit⟩
    intro l hl'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · exact (anyOf_bool h.mark us hn hl).lit
    · exact hi.lit
  refine ⟨?_, by have := h.slt.lit; rwa [ev_dim] at this, by have := h.sltu.lit; rwa [ev_dim] at this⟩
  intro x hx
  unfold srcs at hx
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one1 _ _ (by decide) (by decide) h.r
    · exact one1 [uLUI] _ (by decide) (by decide) fun i hi => cond_bool _ (fun _ => Bool01.nil) fun hh => h.upper _ (by omega)
    · exact one1 [uAUIPC] _ (by decide) (by decide) fun i hi => cond_bool _ (fun _ => Bool01.nil) fun hh =>
        cond_bool _ (fun h2 => h.w _ (by have := blt_true h2; omega)) fun h2 => h.upper _ (by omega)
    · exact one1 [uMISA] _ (by decide) (by decide) fun i hi => cond_bool _ (fun _ => Or.inr (by rw [ev_cst σ h.one]; norm_num)) fun _ => Bool01.nil
    · exact one1 _ _ (by decide) (by decide) h.logic
    · exact one1 _ _ (by decide) (by decide) h.shift
    · exact two _ _ _ (by decide) (by decide) h.inRam h.load
    · exact one1 [uMUL] _ (by decide) (by decide) fun i hi => h.mul i (by omega)
    · exact one1 _ _ (by decide) (by decide) fun i hi => h.mul (i + 32) (by omega)
    · exact one1 _ _ (by decide) (by decide) h.zba
    · exact two [uLW] _ _ (by decide) (by decide) h.inDrom h.data
  · exact h.roLoads h.data h.inDrom x hx
  · rw [List.mem_singleton.mp hx]; exact two [uLW] _ _ (by decide) (by decide) h.inText h.text
  · exact h.roLoads h.text h.inText x hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact one1 _ _ (by decide) (by decide) h.quot
    · exact one1 _ _ (by decide) (by decide) fun i hi => h.mul i (by omega)

/-! ### the sign of the quotient and the signed quotient -/

theorem all_nots (h0 : σ 0 = 1) {f : ℕ → Form} {n x : ℕ} (h : Bits σ f n x) (m : ℕ) (hm : m ≤ n) :
    All σ (nots f 0 m) ↔ x % 2 ^ m = 0 := by
  unfold nots
  rw [all_row]
  constructor
  · intro hh
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < m
    · have := hh i hi
      simp only [Nat.zero_add] at this
      rw [ev_neg σ h0, h i (by omega)] at this
      have hz : B (x.testBit i = true) = 0 := by linarith
      rw [B_eq_zero] at hz
      simp only [Bool.not_eq_true] at hz; simp [hz]
    · simp [hi]
  · intro hh i hi
    simp only [Nat.zero_add]
    rw [ev_neg σ h0, h i (by omega)]
    have : (x % 2 ^ m).testBit i = false := by rw [hh, Nat.zero_testBit]
    rw [Nat.testBit_mod_two_pow] at this
    have : x.testBit i = false := by simpa [hi] using this
    rw [this]; simp [B]

theorem lit_nots (h0 : σ 0 = 1) {f : ℕ → Form} {n x : ℕ} (h : Bits σ f n x) (m : ℕ) (hm : m ≤ n) : ∀ l ∈ nots f 0 m, Lit (ev σ l) := by
  intro l hl
  obtain ⟨t, ht, rfl⟩ := (mem_row _ _).mp hl
  simp only [Nat.zero_add]
  exact ((h.bool (by omega)).neg h0).lit

/-- the sign of the quotient is 0 or 1 -/
theorem sigma_bool (h0 : σ 0 = 1) (hm : Mark σ u) (E : Eqns σ nodes10) (ha : Bits σ A 32 a) (hb : Bits σ Bf 32 b) : Bool01 σ (dim sigmaId) := by
  have hn : (⟨sigmaId, tAnd [signedF, A 31, neg (Bf 31)] ++ tAnd ([signedF, A 31] ++ nots Bf 0 32) (-1) ++ tAnd [signedF, neg (A 31), Bf 31], 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have hs := anyOf_bool hm [uDIV, uREM] (by decide) (by decide)
  have hs' : Bool01 σ signedF := hs
  have ha1 := ha.bool (i := 31) (by omega)
  have hb1 := hb.bool (i := 31) (by omega)
  unfold Bool01
  rw [ev_dim, node_val E hn, evS_append, evS_append, evS_tAnd σ h0, evS_tAnd σ h0, evS_tAnd σ h0, ev_cst σ h0]
  · have key : All σ ([signedF, A 31] ++ nots Bf 0 32) → All σ [signedF, A 31, neg (Bf 31)] := by
      intro hh
      rw [all_append, all_cons, all_cons] at hh
      rw [all_cons, all_cons, all_cons]
      refine ⟨hh.1.1, hh.1.2.1, ?_, all_nil σ⟩
      have := (all_row σ (fun i => neg (Bf i)) 0 32).mp hh.2 31 (by omega)
      simpa using this
    have excl : All σ [signedF, neg (A 31), Bf 31] → ¬All σ [signedF, A 31, neg (Bf 31)] := by
      intro h1 h2
      rw [all_cons, all_cons, all_cons] at h1 h2
      have e1 := h1.2.1
      rw [ev_neg σ h0, h2.2.1] at e1; norm_num at e1
    by_cases p1 : All σ [signedF, A 31, neg (Bf 31)]
    · have p3 : ¬All σ [signedF, neg (A 31), Bf 31] := fun h => excl h p1
      rw [B_true p1, B_false p3]
      by_cases p2 : All σ ([signedF, A 31] ++ nots Bf 0 32)
      · left; rw [B_true p2]; norm_num
      · right; rw [B_false p2]; norm_num
    · have p2 : ¬All σ ([signedF, A 31] ++ nots Bf 0 32) := fun h => p1 (key h)
      rw [B_false p1, B_false p2]
      by_cases p3 : All σ [signedF, neg (A 31), Bf 31]
      · right; rw [B_true p3]; norm_num
      · left; rw [B_false p3]; norm_num
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hs'.lit
    · exact (ha1.neg h0).lit
    · exact hb1.lit
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact hs'.lit
      · exact ha1.lit
    · exact lit_nots h0 hb 32 le_rfl l hl
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hs'.lit
    · exact ha1.lit
    · exact (hb1.neg h0).lit

/-- every bit of the signed quotient is 0 or 1 -/
theorem quot_bool (h0 : σ 0 = 1) (F : Eqns σ nodes12) (hq : Bits σ quo 32 q) (hs : Bool01 σ (dim sigmaId)) (i : ℕ) (hi : i < 32) :
    Bool01 σ (dim (qsId i)) := by
  have hn : (⟨qsId i, tAnd [neg (dim sigmaId), quo i] ++ tAnd ([dim sigmaId, quo i] ++ nots quo 0 i) ++
      tAnd [dim sigmaId, neg (quo i)] ++ tAnd ([dim sigmaId, neg (quo i)] ++ nots quo 0 i) (-1), 0⟩ : Node) ∈ nodes12 := by
    unfold nodes12; simp only [List.mem_append]
    refine Or.inl (Or.inr ?_)
    rw [mem_cat]; exact ⟨i, hi, by simp⟩
  have hb := hq.bool hi
  have hl := lit_nots h0 hq i (by omega)
  unfold Bool01
  rw [ev_dim, node_val F hn, evS_append, evS_append, evS_append, evS_tAnd σ h0, evS_tAnd σ h0, evS_tAnd σ h0, evS_tAnd σ h0, ev_cst σ h0]
  · have r1 : All σ [neg (dim sigmaId), quo i] ↔ ev σ (dim sigmaId) = 0 ∧ ev σ (quo i) = 1 := by
      rw [all_cons, all_cons, ev_neg σ h0]
      exact ⟨fun h => ⟨by linarith [h.1], h.2.1⟩, fun h => ⟨by linarith [h.1], h.2, all_nil σ⟩⟩
    have r2 : All σ ([dim sigmaId, quo i] ++ nots quo 0 i) ↔ ev σ (dim sigmaId) = 1 ∧ ev σ (quo i) = 1 ∧ All σ (nots quo 0 i) := by
      rw [all_append, all_cons, all_cons]
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, all_nil σ⟩, h.2.2⟩⟩
    have r3 : All σ [dim sigmaId, neg (quo i)] ↔ ev σ (dim sigmaId) = 1 ∧ ev σ (quo i) = 0 := by
      rw [all_cons, all_cons, ev_neg σ h0]
      exact ⟨fun h => ⟨h.1, by linarith [h.2.1]⟩, fun h => ⟨h.1, by linarith [h.2], all_nil σ⟩⟩
    have r4 : All σ ([dim sigmaId, neg (quo i)] ++ nots quo 0 i) ↔ ev σ (dim sigmaId) = 1 ∧ ev σ (quo i) = 0 ∧ All σ (nots quo 0 i) := by
      rw [all_append, all_cons, all_cons, ev_neg σ h0]
      exact ⟨fun h => ⟨h.1.1, by linarith [h.1.2.1], h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2.1], all_nil σ⟩, h.2.2⟩⟩
    rw [B_congr r1, B_congr r2, B_congr r3, B_congr r4]
    rcases hs with s | s <;> rcases hb with t | t <;> rw [s, t] <;> by_cases z : All σ (nots quo 0 i) <;> simp [B, z]
  · intro l h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hs.lit
      · exact (hb.neg h0).lit
    · exact hl l h
  · intro l h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact hs.lit
    · exact (hb.neg h0).lit
  · intro l h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hs.lit
      · exact hb.lit
    · exact hl l h
  · intro l h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact (hs.neg h0).lit
    · exact hb.lit

end Chip
