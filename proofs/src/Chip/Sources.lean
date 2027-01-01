/-
Chip.Sources: which source holds the result.  For every operation, every address and every lane one of the 38 sources is selected, or none.
-/
import Chip.Result

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the literals that select the sources, numbered -/
def srcForms : List Form :=
  [addish, uf uLUI, uf uAUIPC, uf uMISA, logicops, shiftops, loadsF, dim inRamId, uf uMUL, mulhs, zbaF, uf uLW, dim inDromId, uf uLBU, uf uLB, uf uLHU,
   uf uLH, EA 0, neg (EA 0), EA 1, neg (EA 1), dim inTextId, anyOf [uDIV, uDIVU], remc]

/-- the literals of each source -/
def srcIdx : List (List ℕ) :=
  [[0], [1], [2], [3], [4], [5], [6, 7], [8], [9], [10], [11, 12], [13, 12, 18, 20], [14, 12, 18, 20], [15, 12, 18, 20], [16, 12, 18, 20],
   [13, 12, 17, 20], [14, 12, 17, 20], [13, 12, 18, 19], [14, 12, 18, 19], [15, 12, 18, 19], [16, 12, 18, 19], [13, 12, 17, 19], [14, 12, 17, 19],
   [11, 21], [13, 21, 18, 20], [14, 21, 18, 20], [15, 21, 18, 20], [16, 21, 18, 20], [13, 21, 17, 20], [14, 21, 17, 20], [13, 21, 18, 19],
   [14, 21, 18, 19], [15, 21, 18, 19], [16, 21, 18, 19], [13, 21, 17, 19], [14, 21, 17, 19], [22], [23]]

theorem srcIdx_ok : srcs.map (fun x => x.1) = srcIdx.map fun l => l.map fun i => srcForms.getD i [] := by decide +kernel

/-- the operations that a literal names -/
def srcOp (i : ℕ) : List ℕ :=
  if i = 0 then [uADD, uADDI, uSUB] else if i = 1 then [uLUI] else if i = 2 then [uAUIPC] else if i = 3 then [uMISA]
  else if i = 4 then [uAND, uANDI, uOR, uORI, uXOR, uXORI] else if i = 5 then [uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI]
  else if i = 6 then [uLB, uLH, uLW, uLBU, uLHU] else if i = 8 then [uMUL] else if i = 9 then [uMULH, uMULHSU, uMULHU]
  else if i = 10 then [uSH1ADD, uSH2ADD, uSH3ADD] else if i = 11 then [uLW] else if i = 13 then [uLBU] else if i = 14 then [uLB]
  else if i = 15 then [uLHU] else if i = 16 then [uLH] else if i = 22 then [uDIV, uDIVU] else [uREM, uREMU]

/-- the truth of the numbered literals: the three memories, the two lowest bits of the address, the operation -/
def srcK (u : ℕ) (ram data text e0 e1 : Bool) (i : ℕ) : Option Bool :=
  if i = 7 then some ram else if i = 12 then some data else if i = 21 then some text else if i = 17 then some e0 else if i = 18 then some (!e0)
  else if i = 19 then some e1 else if i = 20 then some (!e1) else if i < 24 then some (decide (u ∈ srcOp i)) else none

/-- what selects a source at a position -/
structure SrcSees (σ : Val) (u : ℕ) (ram data text e0 e1 : Bool) : Prop where
  one : σ 0 = 1
  mark : Mark σ u
  ram : σ inRamId = B (ram = true)
  data : σ inDromId = B (data = true)
  text : σ inTextId = B (text = true)
  e0 : ev σ (EA 0) = B (e0 = true)
  e1 : ev σ (EA 1) = B (e1 = true)

theorem srcOp_ok : ∀ i, i < 24 → i ∉ [7, 12, 17, 18, 19, 20, 21] →
    srcForms.getD i [] = anyOf (srcOp i) ∧ (srcOp i).Nodup ∧ ∀ v ∈ srcOp i, v < 59 := by decide +kernel

variable {σ : Val} {u : ℕ} {ram data text e0 e1 : Bool}

theorem SrcSees.knows (h : SrcSees σ u ram data text e0 e1) : Knows σ srcForms (srcK u ram data text e0 e1) := by
  intro i b hb
  have neg' : ∀ {f : Form} {c : Bool}, ev σ f = B (c = true) → ev σ (neg f) = B ((!c) = true) := by
    intro f c hf; rw [ev_neg σ h.one, hf, B_not_bool]
  unfold srcK at hb
  by_cases c1 : i = 7
  · subst c1; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ (dim inRamId) = _; rw [ev_dim]; exact h.ram
  rw [ite_eq_right c1] at hb
  by_cases c2 : i = 12
  · subst c2; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ (dim inDromId) = _; rw [ev_dim]; exact h.data
  rw [ite_eq_right c2] at hb
  by_cases c3 : i = 21
  · subst c3; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ (dim inTextId) = _; rw [ev_dim]; exact h.text
  rw [ite_eq_right c3] at hb
  by_cases c4 : i = 17
  · subst c4; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb; exact h.e0
  rw [ite_eq_right c4] at hb
  by_cases c5 : i = 18
  · subst c5; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb; exact neg' h.e0
  rw [ite_eq_right c5] at hb
  by_cases c6 : i = 19
  · subst c6; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb; exact h.e1
  rw [ite_eq_right c6] at hb
  by_cases c7 : i = 20
  · subst c7; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb; exact neg' h.e1
  rw [ite_eq_right c7] at hb
  by_cases c8 : i < 24
  · rw [ite_eq_left c8] at hb; simp only [Option.some.injEq] at hb; subst hb
    obtain ⟨e, n, l⟩ := srcOp_ok i c8 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    rw [e, ev_anyOf h.mark _ n l]; exact B_congr (by simp)
  · rw [ite_eq_right c8] at hb; simp at hb

/-- the check singles source `k` out: the result is its number -/
theorem SrcSees.active (h : SrcSees σ u ram data text e0 e1) (V : ValIn σ u) (E : Eqns σ nodes20) (hu : u ∉ [uSLT, uSLTI, uSLTU, uSLTIU]) (k : ℕ)
    (hc : chkPick srcIdx (srcK u ram data text e0 e1) k = true) {x : Src} (hx : srcs[k]? = some x) {v : ℕ} (hv : v < 2 ^ 32) (hb : Bits σ x.2 32 v) :
    Res σ v := by
  obtain ⟨l, h1, h2, h3⟩ := pick_one h.knows srcIdx_ok hc
  rw [List.getElem?_map, hx] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  exact res_active V E hu hx (by rw [h1]; exact h2) (fun j y hj hne => h3 j y.1 (by rw [List.getElem?_map, hj]; rfl) hne) hv hb

/-- the check shuts all sources -/
theorem SrcSees.shut (h : SrcSees σ u ram data text e0 e1) (hc : chkNone srcIdx (srcK u ram data text e0 e1) = true) : ∀ y ∈ srcs, ¬All σ y.1 :=
  fun y hy => pick_none h.knows srcIdx_ok hc y.1 (List.mem_map.mpr ⟨y, hy, rfl⟩)

/-! ### a piece of a word, extended -/

theorem ext_none {f : ℕ → Form} {d lo n : ℕ} (h : Bits σ f 32 d) (hm : lo + n ≤ 32) : Bits σ (ext f lo n none) 32 (field d lo n) := by
  intro i hi
  unfold ext
  rw [testBit_field]
  by_cases hh : i < n
  · have b : Nat.blt i n = true := by rw [Nat.blt_eq]; exact hh
    rw [b, Bool.cond_true, h _ (by omega)]; simp [hh]
  · have b : Nat.blt i n = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact hh
    rw [b, Bool.cond_false]; simp [hh, B]

theorem ext_some {f : ℕ → Form} {d lo n : ℕ} (h : Bits σ f 32 d) (h0 : 0 < n) (hm : lo + n ≤ 32) :
    Bits σ (ext f lo n (some (lo + (n - 1)))) 32 (sext n (field d lo n)) := by
  intro i hi
  unfold ext
  rw [testBit_sext h0 (by omega) (field_lt d lo n) hi, testBit_field]
  by_cases hh : i < n
  · have b : Nat.blt i n = true := by rw [Nat.blt_eq]; exact hh
    rw [b, Bool.cond_true, h _ (by omega), Nat.min_eq_left (by omega)]; simp [hh]
  · have b : Nat.blt i n = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact hh
    rw [b, Bool.cond_false, Nat.min_eq_right (by omega)]
    show ev σ (f (lo + (n - 1))) = _
    rw [h _ (by omega)]; simp [h0]

/-! ### loads -/

/-- the address is a multiple of the size of the load -/
def Aligned (u e : ℕ) : Prop := (u = uLW → e % 4 = 0) ∧ (u = uLH ∨ u = uLHU → e % 2 = 0)

/-- the test and the bits of the read-only data (`tx = false`) or of the text buffer (`tx = true`) -/
def roIns (tx : Bool) : ℕ := if tx then inTextId else inDromId
def roF (tx : Bool) : ℕ → Form := if tx then tmem else d1 dbitId
/-- the number of the source for a byte or a halfword at lane `l` -/
def roPick (tx sg half : Bool) (l : ℕ) : ℕ :=
  (if tx then 24 else 11) + [0, 4, 6, 10].getD l 0 + (if half then 2 else 0) + if sg then 1 else 0
def roOp (sg half : Bool) : ℕ := if half then (if sg then uLH else uLHU) else if sg then uLB else uLBU

theorem byte_chk : ∀ tx sg : Bool, ∀ l, l < 4 →
    chkPick srcIdx (srcK (roOp sg false) false (!tx) tx (decide (l % 2 = 1)) (decide (l / 2 = 1))) (roPick tx sg false l) = true := by decide +kernel
theorem half_chk : ∀ tx sg : Bool, ∀ h, h < 2 →
    chkPick srcIdx (srcK (roOp sg true) false (!tx) tx false (decide (h = 1))) (roPick tx sg true (2 * h)) = true := by decide +kernel
theorem word_chk : ∀ tx e0 e1 : Bool, chkPick srcIdx (srcK uLW false (!tx) tx e0 e1) (if tx then 23 else 10) = true := by decide +kernel

theorem byte_src (tx sg : Bool) (l : ℕ) (hl : l < 4) : srcs[roPick tx sg false l]? =
    some ([uf (roOp sg false), dim (roIns tx)] ++ lane l, ext (roF tx) (8 * l) 8 (if sg then some (8 * l + (8 - 1)) else none)) := by
  interval_cases l <;> cases tx <;> cases sg <;> rfl
theorem half_src (tx sg : Bool) (h : ℕ) (hh : h < 2) : srcs[roPick tx sg true (2 * h)]? =
    some ([uf (roOp sg true), dim (roIns tx)] ++ lane (2 * h), ext (roF tx) (8 * (2 * h)) 16 (if sg then some (8 * (2 * h) + (16 - 1)) else none)) := by
  interval_cases h <;> cases tx <;> cases sg <;> rfl
theorem word_src (tx : Bool) : srcs[if tx then 23 else 10]? = some ([uf uLW, dim (roIns tx)], roF tx) := by cases tx <;> rfl
theorem roOp_ok : ∀ sg half : Bool, roOp sg half ∉ [uSLT, uSLTI, uSLTU, uSLTIU] := by decide

/-- a load from one of the two read-only memories: the piece of the word `d` that stands at the address `e` -/
theorem SrcSees.ro_load (tx : Bool) {e d : ℕ} (h : SrcSees σ u false (!tx) tx (decide (e % 2 = 1)) (decide (e / 2 % 2 = 1))) (V : ValIn σ u)
    (E : Eqns σ nodes20) (hu : u ∈ [uLB, uLH, uLW, uLBU, uLHU]) (ha : Aligned u e) (hd : d < 2 ^ 32) (hb : Bits σ (roF tx) 32 d) :
    Res σ (loadVal u e d) := by
  have f8 : ∀ lo, field d lo 8 < 2 ^ 32 := fun lo => lt_of_lt_of_le (field_lt d lo 8) (by norm_num)
  have f16 : ∀ lo, field d lo 16 < 2 ^ 32 := fun lo => lt_of_lt_of_le (field_lt d lo 16) (by norm_num)
  have s8 : ∀ lo, sext 8 (field d lo 8) < 2 ^ 32 := fun lo => sext_lt (by norm_num) (field_lt d lo 8)
  have s16 : ∀ lo, sext 16 (field d lo 16) < 2 ^ 32 := fun lo => sext_lt (by norm_num) (field_lt d lo 16)
  -- bytes
  have byte : ∀ sg, u = roOp sg false → Res σ (if sg then sext 8 (field d (8 * (e % 4)) 8) else field d (8 * (e % 4)) 8) := by
    intro sg hsg
    subst hsg
    have hl : e % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have c := byte_chk tx sg (e % 4) hl
    rw [show e % 4 % 2 = e % 2 by omega, show e % 4 / 2 = e / 2 % 2 by omega] at c
    refine h.active V E (roOp_ok sg false) _ c (byte_src tx sg (e % 4) hl) ?_ ?_
    · cases sg
      · exact f8 _
      · exact s8 _
    · cases sg
      · exact ext_none hb (by omega)
      · exact ext_some hb (by norm_num) (by omega)
  -- halfwords
  have half : ∀ sg, u = roOp sg true → e % 2 = 0 → Res σ (if sg then sext 16 (field d (8 * (e % 4)) 16) else field d (8 * (e % 4)) 16) := by
    intro sg hsg hz
    subst hsg
    have hl : e / 2 % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have c := half_chk tx sg (e / 2 % 2) hl
    have e2 : e % 4 = 2 * (e / 2 % 2) := by omega
    rw [show decide (e % 2 = 1) = false by simp; omega] at h
    rw [e2]
    refine h.active V E (roOp_ok sg true) _ c (half_src tx sg (e / 2 % 2) hl) ?_ ?_
    · cases sg
      · exact f16 _
      · exact s16 _
    · cases sg
      · exact ext_none hb (by omega)
      · exact ext_some hb (by norm_num) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact byte true rfl
  · have hz := ha.2 (Or.inl rfl)
    rw [show loadVal uLH e d = if e % 2 = 0 then sext 16 (field d (8 * (e % 4)) 16) else 0 from rfl, ite_eq_left hz]
    exact half true rfl hz
  · have hz := ha.1 rfl
    rw [show loadVal uLW e d = if e % 4 = 0 then d else 0 from rfl, ite_eq_left hz]
    exact h.active V E (by decide) _ (word_chk tx _ _) (word_src tx) hd hb
  · exact byte false rfl
  · have hz := ha.2 (Or.inr rfl)
    rw [show loadVal uLHU e d = if e % 2 = 0 then field d (8 * (e % 4)) 16 else 0 from rfl, ite_eq_left hz]
    exact half false rfl hz

/-- a load from the working memory, whose units have already taken the piece out of the word -/
theorem SrcSees.ram_load (h : SrcSees σ u true false false e0 e1) (V : ValIn σ u) (E : Eqns σ nodes20) (hu : u ∈ [uLB, uLH, uLW, uLBU, uLHU])
    {v : ℕ} (hv : v < 2 ^ 32) (hb : Bits σ (d1 ldId) 32 v) : Res σ v := by
  have c : ∀ e0 e1 : Bool, ∀ u ∈ [uLB, uLH, uLW, uLBU, uLHU], chkPick srcIdx (srcK u true false false e0 e1) 6 = true := by decide +kernel
  have n : ∀ u ∈ [uLB, uLH, uLW, uLBU, uLHU], u ∉ [uSLT, uSLTI, uSLTU, uSLTIU] := by decide
  exact h.active V E (n u hu) 6 (c e0 e1 u hu) (x := ([loadsF, dim inRamId], d1 ldId)) rfl hv hb

/-! ### operations with one source, and with none -/

/-- the operations of the registers and constants: their source does not depend on the memories -/
theorem SrcSees.simple (h : SrcSees σ u ram data text e0 e1) (V : ValIn σ u) (E : Eqns σ nodes20) {k : ℕ} (hk : k ∈ [0, 1, 2, 3, 4, 5]) (hu : u ∈ srcOp k)
    {x : Src} (hx : srcs[k]? = some x) {v : ℕ} (hv : v < 2 ^ 32) (hb : Bits σ x.2 32 v) : Res σ v := by
  have c : ∀ ram data text e0 e1 : Bool, ∀ k ∈ [0, 1, 2, 3, 4, 5], ∀ u ∈ srcOp k, chkPick srcIdx (srcK u ram data text e0 e1) k = true := by
    decide +kernel
  have n : ∀ k ∈ [0, 1, 2, 3, 4, 5], ∀ u ∈ srcOp k, u ∉ [uSLT, uSLTI, uSLTU, uSLTIU] := by decide +kernel
  exact h.active V E (n k hk u hu) k (c _ _ _ _ _ k hk u hu) hx hv hb

/-- the operations without a source: comparisons, branches, jumps, stores and those that do nothing -/
def noSrc : List ℕ := [uILLEGAL, uSLT, uSLTI, uSLTU, uSLTIU, uSB, uSH, uSW, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU, uJAL, uJALR, uECALL, uEBREAK, uFENCE]

theorem SrcSees.idle (h : SrcSees σ u ram data text e0 e1) (hu : u ∈ noSrc) : ∀ y ∈ srcs, ¬All σ y.1 := by
  have c : ∀ ram data text e0 e1 : Bool, ∀ u ∈ noSrc, chkNone srcIdx (srcK u ram data text e0 e1) = true := by decide +kernel
  exact h.shut (c _ _ _ _ _ u hu)

/-- a load from an address that belongs to no memory -/
theorem SrcSees.no_memory (h : SrcSees σ u false false false e0 e1) (hu : u ∈ [uLB, uLH, uLW, uLBU, uLHU]) : ∀ y ∈ srcs, ¬All σ y.1 := by
  have c : ∀ e0 e1 : Bool, ∀ u ∈ [uLB, uLH, uLW, uLBU, uLHU], chkNone srcIdx (srcK u false false false e0 e1) = true := by decide +kernel
  exact h.shut (c _ _ u hu)

/-- a halfword at an odd address of a read-only memory -/
theorem SrcSees.odd_half (tx : Bool) (h : SrcSees σ u false (!tx) tx true e1) (hu : u ∈ [uLH, uLHU]) : ∀ y ∈ srcs, ¬All σ y.1 := by
  have c : ∀ tx e1 : Bool, ∀ u ∈ [uLH, uLHU], chkNone srcIdx (srcK u false (!tx) tx true e1) = true := by decide +kernel
  exact h.shut (c _ _ u hu)

end Chip
