/-
Chip.Front: at every position of a run, the counters, the anchor, the run mark and the bytes of the current instruction word.
-/
import Chip.HeadsFront
import Chip.Sem

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the marks of a token -/

/-- a jump or a refresh: the tokens that set the anchor -/
def Tok.jr (t : Tok) : Prop := t.fam = M.fJ ∨ t.fam = M.fR
instance (t : Tok) : Decidable (Tok.jr t) := by unfold Tok.jr; infer_instance
/-- the token ends a record, or is the start token -/
def Tok.begins (t : Tok) : Prop := t.final = true ∨ t.fam = M.fGO
instance (t : Tok) : Decidable (Tok.begins t) := by unfold Tok.begins; infer_instance
/-- the token belongs to a division -/
def Tok.quot (t : Tok) : Prop := t.fam = M.fQS ∨ t.fam = M.fQD
instance (t : Tok) : Decidable (Tok.quot t) := by unfold Tok.quot; infer_instance

/-- the counters at a position: anchor, instructions since it was set, tokens of the record, tokens since the last one of a division, and whether
the machine runs -/
structure Ctl where
  anchor : ℕ
  n : ℕ
  j : ℕ
  v : ℕ
  run : Bool

/-- how one token changes the counters -/
def Ctl.next (c : Ctl) (t : Tok) : Ctl where
  anchor := if Tok.jr t then t.pay else c.anchor
  n := if Tok.jr t then 0 else if t.final = true then c.n + 1 else c.n
  j := if Tok.begins t then 0 else c.j + 1
  v := if Tok.begins t ∨ Tok.quot t then 0 else c.v + 1
  run := if t.fam = M.fGO then true else if t.fam = M.fHALT then false else c.run

/-- the counters after position `n + 2` -/
def ctl (tok : ℕ → Tok) (c : Ctl) : ℕ → Ctl
  | 0 => c
  | n + 1 => (ctl tok c n).next (tok (n + 3))

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n)
include T hn

theorem Trace.one : σ n 0 = 1 := by
  rw [T.feat n hn 0 ⟨by norm_num, by norm_num, by norm_num⟩]; simp [Chip.feat]

/-- the mark of a family -/
theorem Trace.fam (k : ℕ) (hk : k < 20) : ev (σ n) (dim (k + 1)) = B ((tok n).fam = k) := by
  rw [ev_dim, T.feat n hn (k + 1) ⟨by omega, by omega, by omega⟩]
  unfold Chip.feat
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  exact B_congr (by simp)

theorem Trace.text0 : ev (σ n) isText = 0 := by
  unfold isText; rw [ev_dim, T.feat n hn 153 ⟨by omega, by omega, by omega⟩]; simp [Chip.feat]
theorem Trace.tco0 : ev (σ n) isTCO = 0 := by
  unfold isTCO; rw [ev_dim, T.feat n hn 156 ⟨by omega, by omega, by omega⟩]; simp [Chip.feat]
theorem Trace.tcc0 : ev (σ n) isTCC = 0 := by
  unfold isTCC; rw [ev_dim, T.feat n hn 157 ⟨by omega, by omega, by omega⟩]; simp [Chip.feat]

omit T hn in
/-- a token has one family: the sum of the marks of several families -/
theorem fams_sum {σ : Val} {f : ℕ} (l : List ℕ) (hl : l.Nodup) (h : ∀ k ∈ l, ev σ (dim (k + 1)) = B (f = k)) :
    ev σ (l.map fun k => (k + 1, (1 : ℤ))) = B (f ∈ l) := by
  induction l with
  | nil => simp [B]
  | cons a l ih =>
    have e : ev σ ((a :: l).map fun k => (k + 1, (1 : ℤ))) = ev σ (dim (a + 1)) + ev σ (l.map fun k => (k + 1, (1 : ℤ))) := by
      simp [dim]
    rw [e, ih (List.nodup_cons.mp hl).2 fun k hk => h k (List.mem_cons_of_mem _ hk), h a List.mem_cons_self]
    by_cases ha : f = a
    · subst ha; rw [B_true rfl, B_false (List.nodup_cons.mp hl).1, B_true List.mem_cons_self]; norm_num
    · rw [B_false ha, zero_add]; exact B_congr (by simp [ha])

theorem Trace.fams (l : List ℕ) (hl : l.Nodup) (h20 : ∀ k ∈ l, k < 20) (f : Form) (hf : f = l.map fun k => (k + 1, (1 : ℤ))) :
    ev (σ n) f = B ((tok n).fam ∈ l) := by
  rw [hf]; exact fams_sum l hl fun k hk => T.fam hn k (h20 k hk)

theorem Trace.jr : ev (σ n) isJR = B (Tok.jr (tok n)) := by
  rw [T.fams hn [4, 5] (by decide) (by decide) isJR rfl]
  exact B_congr (by unfold Tok.jr M.fJ M.fR; simp)
omit T hn in
theorem final_iff (t : Tok) : t.final = true ↔ t.fam ∈ [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17] := by
  unfold Tok.final M.fF0 M.fF1 M.fF2 M.fJ M.fR M.fBYTE M.fNT M.fST0 M.fST1 M.fSS0 M.fSS1 M.fHALT
  simp only [Bool.or_eq_true, decide_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]; tauto
theorem Trace.recStart : ev (σ n) recStart = B (Tok.begins (tok n)) := by
  rw [T.fams hn [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18] (by decide) (by decide) Chip.recStart rfl]
  apply B_congr; unfold Tok.begins; rw [final_iff, M.fGO]
  simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
theorem Trace.vReset : ev (σ n) vReset = B (Tok.begins (tok n) ∨ Tok.quot (tok n)) := by
  rw [T.fams hn [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 9, 10] (by decide) (by decide) Chip.vReset rfl]
  apply B_congr; unfold Tok.begins Tok.quot; rw [final_iff, M.fGO, M.fQS, M.fQD]
  simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
theorem Trace.commit : ev (σ n) commitStep = B ((tok n).final = true ∧ ¬Tok.jr (tok n)) := by
  rw [T.fams hn [1, 2, 3, 6, 12, 13, 14, 15, 16, 17] (by decide) (by decide) commitStep rfl]
  apply B_congr; rw [final_iff]; unfold Tok.jr M.fJ M.fR
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h; refine ⟨by tauto, ?_⟩; omega
  · rintro ⟨h, h'⟩; tauto

/-- the payload bits of a jump or refresh -/
theorem Trace.jrPay (h : Tok.jr (tok n)) (i : ℕ) (hi : i < 16) : ev (σ n) (pJ i ++ pR i) = B ((tok n).pay.testBit i = true) := by
  rw [ev_append]; unfold pJ pR
  rw [ev_dim, ev_dim, T.feat n hn (68 + i) ⟨by omega, by omega, by omega⟩, T.feat n hn (84 + i) ⟨by omega, by omega, by omega⟩]
  unfold Chip.feat
  simp only [show ¬(68 + i = 0) by omega, show ¬(68 + i ≤ 20) by omega, show ¬(68 + i < 36) by omega, show ¬(68 + i < 51) by omega,
    show ¬(68 + i < 66) by omega, show ¬(68 + i < 68) by omega, show 68 + i < 84 by omega, show ¬(84 + i = 0) by omega, show ¬(84 + i ≤ 20) by omega,
    show ¬(84 + i < 36) by omega, show ¬(84 + i < 51) by omega, show ¬(84 + i < 66) by omega, show ¬(84 + i < 68) by omega, show ¬(84 + i < 84) by omega,
    show 84 + i < 100 by omega, ite_true, ite_false, show 68 + i - 68 = i by omega, show 84 + i - 84 = i by omega]
  unfold M.fJ M.fR
  rcases h with h | h
  · rw [M.fJ] at h; rw [h]; simp [B]
  · rw [M.fR] at h; rw [h]; simp [B]

end

/-! ### the attention part of the first layer -/

theorem hd_reg (σ : Vals) (n m : ℕ) (f : ℕ → Form) (g : Form) (dest : ℕ → ℕ) (S : ℕ → St) (v : ℕ) :
    hdOut σ n (regHead m f g dest) S v = vhOut σ n [pick 0 (cst 1)] (regVH m f g dest) (S 0) v := hdOut_one σ n _ _ _ S v
theorem hd_cnt (σ : Vals) (n : ℕ) (r s : Form) (d : ℕ) (S : ℕ → St) (v : ℕ) :
    hdOut σ n (counterHead r s d) S v = vhOut σ n [pick 0 (neg r), pick 1 (neg r)] (cntVH r s d) (S 0) v := hdOut_one σ n _ _ _ S v

theorem part1_out (σ : Vals) (n : ℕ) (S : ℕ → ℕ → St) (v : ℕ) : partOut σ n heads1 S v =
    vhOut σ n [pick 0 (cst 1)] (regVH 16 (fun i => pJ i ++ pR i) isJR (fun i => 286 + i)) (S 0 0) v +
    (vhOut σ n [pick 0 (neg isJR), pick 1 (neg isJR)] (cntVH isJR commitStep 302) (S 1 0) v +
    (vhOut σ n [pick 0 (neg recStart), pick 1 (neg recStart)] (cntVH recStart (neg recStart ++ smul (-1) isText) 303) (S 2 0) v +
    (vhOut σ n [pick 0 (neg vReset), pick 1 (neg vReset)] (cntVH vReset (neg vReset ++ smul (-1) isText) 304) (S 3 0) v +
    (vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isGO) (isGO ++ isHALT) (fun _ => 437)) (S 4 0) v +
     vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) (S 5 0) v)))) := by
  simp only [partOut, heads1, numbered, List.sum_cons, List.sum_nil, add_zero, hd_reg, hd_cnt]

theorem reg_dest {m : ℕ} {f : ℕ → Form} {g : Form} {dest : ℕ → ℕ} {v : ℕ} (h : ∀ i, i < m → dest i ≠ v) : ∀ o ∈ (regVH m f g dest).out, o.2.1 ≠ v := by
  intro o ho
  have ho' : o ∈ tab m fun i => (2 + i, dest i, (128 : ℤ)) := ho
  rw [tab_eq] at ho'
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ho'
  exact h i (List.mem_range.mp hi)
theorem cnt_dest {r s : Form} {d v : ℕ} (h : d ≠ v) : ∀ o ∈ (cntVH r s d).out, o.2.1 ≠ v := by
  intro o ho
  have ho' : o ∈ [(2, d, (128 : ℤ))] := ho
  rw [List.mem_singleton.mp ho']; exact h

/-- the control state of a run at position `n`: what the first attention part holds and reads -/
structure Ctrl (σ : Vals) (S : States) (n : ℕ) (c : Ctl) : Prop where
  pcRow : ∀ i, S 1 0 0 n 0 i = bitRow 16 c.anchor i
  cntRow : CntRow (S 1 1 0 n) c.n
  jRow : 3 ≤ n → CntRow (S 1 2 0 n) c.j
  vRow : 3 ≤ n → CntRow (S 1 3 0 n) c.v
  runRow : 3 ≤ n → ∀ i, S 1 4 0 n 0 i = bitRow 1 (if c.run = true then 1 else 0) i
  armRow : (∀ i, S 1 5 0 n 0 i = 0) ∨ ∃ a, ∀ i, S 1 5 0 n 0 i = bitRow 1 a i

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S)
include T

/-- the values that the first attention part gives at a position -/
structure FrontVals (σ : Val) (c : Ctl) : Prop where
  anchor : Bits σ anchorF 16 c.anchor
  n : ev σ isJR = 0 → ev σ xn = (1 / 2) ^ c.n
  j : ev σ recStart = 0 → ev σ xj = (1 / 2) ^ c.j
  v : ev σ vReset = 0 → ev σ xv = (1 / 2) ^ c.v
  run : ev σ running = B (c.run = true)
  armed : Bool01 σ armed

theorem ctrl_step {n : ℕ} (hn : 3 ≤ n) {c : Ctl} (h : Ctrl σ S (n - 1) c) (h16 : c.anchor < 2 ^ 16) (hrun : n = 3 → (tok n).fam = M.fGO) :
    Ctrl σ S n (c.next (tok n)) ∧ FrontVals (σ n) (c.next (tok n)) := by
  have h0 := T.one hn
  have st := fun j (hd : HD) (v : VH) (e1 : heads1[j]? = some hd) (e2 : hd.vh[0]? = some v) => T.state n hn 1 j 0 hd e1 v e2
  have s0 := st 0 _ _ rfl rfl
  have s1 := st 1 _ _ rfl rfl
  have s2 := st 2 _ _ rfl rfl
  have s3 := st 3 _ _ rfl rfl
  have s4 := st 4 _ _ rfl rfl
  have s5 := st 5 _ _ rfl rfl
  have ejr := T.jr hn
  have ecm := T.commit hn
  have ers := T.recStart hn
  have evr := T.vReset hn
  have etx := T.text0 hn
  have ego : ev (σ n) isGO = B ((tok n).fam = 18) := T.fam hn 18 (by norm_num)
  have eha : ev (σ n) isHALT = B ((tok n).fam = 17) := T.fam hn 17 (by norm_num)
  have b01 : ∀ {f : Form} {p : Prop} [Decidable p], ev (σ n) f = B p → Bool01 (σ n) f := by
    intro f p _ h; unfold Bool01; rw [h]; by_cases hp : p
    · right; exact B_true hp
    · left; exact B_false hp
  -- the anchor
  have r0 : ∀ i, S 1 0 0 n 0 i = bitRow 16 (c.next (tok n)).anchor i := by
    intro i
    rw [s0]
    have := reg_step (S := S 1 0 0 (n - 1)) (dest := fun i => 286 + i) (f := fun i => pJ i ++ pR i) (g := isJR) (m := 16) (b := (tok n).pay) h0 h.pcRow
      (by rw [ejr]; exact Lit.b _) (fun hg i hi => T.jrPay hn (B_eq_one.mp (ejr ▸ hg)) i hi) i
    refine this.trans ?_
    congr 1
    show _ = if Tok.jr (tok n) then _ else _
    by_cases hj : Tok.jr (tok n)
    · rw [ite_eq_left hj, ite_eq_left (by rw [ejr, B_true hj])]
    · rw [ite_eq_right hj, ite_eq_right (by rw [ejr, B_false hj]; norm_num)]
  -- the count of instructions
  obtain ⟨r1, q1⟩ := cnt_step (S := S 1 1 0 (n - 1)) (reset := isJR) (stp := commitStep) (dest := 302) h0 h.cntRow (b01 ejr) (fun _ => b01 ecm)
  have r1' : CntRow (S 1 1 0 n) (c.next (tok n)).n := by
    rw [s1]
    have e : cntNext (σ n) isJR commitStep c.n = (c.next (tok n)).n := by
      unfold cntNext Ctl.next
      by_cases hj : Tok.jr (tok n)
      · rw [ite_eq_left (by rw [ejr, B_true hj])]; simp [hj]
      · rw [ite_eq_right (by rw [ejr, B_false hj]; norm_num)]
        by_cases hf : (tok n).final = true
        · rw [ite_eq_left (by rw [ecm, B_true ⟨hf, hj⟩])]; simp [hj, hf]
        · rw [ite_eq_right (by rw [ecm, B_false (fun h => hf h.1)]; norm_num)]; simp [hj, hf]
    rw [← e]; exact r1
  -- the place in the record and the tokens since a quotient digit
  have cn : ∀ (reset : Form) (p : Prop) [Decidable p] (x dest k : ℕ), ev (σ n) reset = B p → (n = 3 → p) →
      S 1 x 0 n = stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset (neg reset ++ smul (-1) isText) dest) (S 1 x 0 (n - 1)) →
      (3 ≤ n - 1 → CntRow (S 1 x 0 (n - 1)) k) → CntRow (S 1 x 0 n) (if p then 0 else k + 1) ∧
      (ev (σ n) reset = 0 → ∀ c, S 1 x 0 n 1 c = if c < 2 then 16777216 else 0) := by
    intro reset p _ x dest k hr h3 hs hk
    have hstp : ev (σ n) (neg reset ++ smul (-1) isText) = 1 - ev (σ n) reset := by rw [ev_append, ev_neg _ h0, ev_smul, etx]; ring
    by_cases hp : p
    · rw [ite_eq_left hp, hs]
      exact ⟨cnt_reset _ h0 (by rw [hr, B_true hp]), fun h => by rw [hr, B_true hp] at h; norm_num at h⟩
    · have hn4 : 3 ≤ n - 1 := by have : n ≠ 3 := fun h => hp (h3 h); omega
      have he : ev (σ n) reset = 0 := by rw [hr, B_false hp]
      obtain ⟨a1, a2⟩ := cnt_step (S := S 1 x 0 (n - 1)) (reset := reset) (stp := neg reset ++ smul (-1) isText) (dest := dest) h0 (hk hn4)
        (Or.inl he) (fun _ => Or.inr (by rw [hstp, he]; norm_num))
      have e : cntNext (σ n) reset (neg reset ++ smul (-1) isText) k = k + 1 := by
        unfold cntNext; rw [ite_eq_right (by rw [he]; norm_num), ite_eq_left (by rw [hstp, he]; norm_num)]
      rw [e] at a1
      rw [ite_eq_right hp, hs]; exact ⟨a1, a2⟩
  have g3 : n = 3 → Tok.begins (tok n) := fun h => Or.inr (hrun h)
  obtain ⟨r2, q2⟩ := cn Chip.recStart (Tok.begins (tok n)) 2 303 c.j ers g3 s2 h.jRow
  obtain ⟨r3, q3⟩ := cn Chip.vReset (Tok.begins (tok n) ∨ Tok.quot (tok n)) 3 304 c.v evr (fun h => Or.inl (g3 h)) s3 h.vRow
  -- the run mark
  have r4 : ∀ i, S 1 4 0 n 0 i = bitRow 1 (if (c.next (tok n)).run = true then 1 else 0) i := by
    intro i
    rw [s4]
    have eg : ev (σ n) (isGO ++ isHALT) = B ((tok n).fam = 18 ∨ (tok n).fam = 17) := by
      rw [ev_append, ego, eha]
      by_cases h1 : (tok n).fam = 18
      · rw [B_true h1, B_false (by omega), B_true (Or.inl h1)]; norm_num
      · rw [B_false h1, zero_add]; exact B_congr (by simp [h1])
    by_cases hg : (tok n).fam = 18
    · have : (c.next (tok n)).run = true := by unfold Ctl.next M.fGO; simp [hg]
      rw [this]
      exact reg_write (dest := fun _ => 437) (f := fun _ => isGO) (g := isGO ++ isHALT) (m := 1) (b := 1) _ h0 (by rw [eg, B_true (Or.inl hg)])
        (fun i hi => by rw [ego, B_true hg, show i = 0 by omega]; simp [B]) i
    · by_cases hh : (tok n).fam = 17
      · have : (c.next (tok n)).run = false := by unfold Ctl.next M.fGO M.fHALT; simp [hh]
        rw [this]
        exact reg_write (dest := fun _ => 437) (f := fun _ => isGO) (g := isGO ++ isHALT) (m := 1) (b := 0) _ h0 (by rw [eg, B_true (Or.inr hh)])
          (fun i hi => by rw [ego, B_false hg, show i = 0 by omega]; simp [B]) i
      · have hr : (c.next (tok n)).run = c.run := by unfold Ctl.next M.fGO M.fHALT; simp [hh, hg]
        have hn4 : 3 ≤ n - 1 := by have : n ≠ 3 := fun h => hg (hrun h); omega
        have := reg_step (S := S 1 4 0 (n - 1)) (dest := fun _ => 437) (f := fun _ => isGO) (g := isGO ++ isHALT) (m := 1) (b := 0) h0 (h.runRow hn4)
          (by rw [eg]; exact Lit.b _) (fun hg' => by rw [eg, B_eq_one] at hg'; tauto) i
        rw [ite_eq_right (by rw [eg, B_false (by tauto)]; norm_num)] at this
        rw [hr]; exact this
  -- the mark of an open tool call
  have r5 : S 1 5 0 n = S 1 5 0 (n - 1) := by
    rw [s5]
    exact stepSt_closed h0 _ _ (v := regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) rfl rfl (by rw [ev_append, T.tco0 hn, T.tcc0 hn]; ring)
  have r5' := h.armRow
  rw [← r5] at r5'
  refine ⟨⟨r0, r1', fun _ => r2, fun _ => r3, fun _ => r4, r5'⟩, ?_⟩
  -- what is read
  have mk : ∀ v, ((286 ≤ v ∧ v < 305) ∨ v = 437 ∨ v = 438) → ev (σ n) (dim v) = partOut σ n heads1 (fun j x => S 1 j x n) v := by
    intro v hv; rw [ev_dim]; exact T.made n hn 1 v hv
  have z0 : ∀ v, (∀ i, i < 16 → 286 + i ≠ v) → vhOut σ n [pick 0 (cst 1)] (regVH 16 (fun i => pJ i ++ pR i) isJR (fun i => 286 + i)) (S 1 0 0 n) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest hv)
  have z4 : ∀ v, v ≠ 437 → vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isGO) (isGO ++ isHALT) (fun _ => 437)) (S 1 4 0 n) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest fun _ _ => Ne.symm hv)
  have z5 : ∀ v, v ≠ 438 → vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) (S 1 5 0 n) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest fun _ _ => Ne.symm hv)
  have zc : ∀ (r s : Form) (d x v : ℕ), v ≠ d → vhOut σ n [pick 0 (neg r), pick 1 (neg r)] (cntVH r s d) (S 1 x 0 n) v = 0 :=
    fun r s d x v hv => vhOut_zero _ _ _ _ _ _ (cnt_dest (Ne.symm hv))
  have z1 := zc isJR commitStep 302 1
  have z2 := zc Chip.recStart (neg Chip.recStart ++ smul (-1) isText) 303 2
  have z3 := zc Chip.vReset (neg Chip.vReset ++ smul (-1) isText) 304 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold anchorF
    rw [mk _ (by omega), part1_out, z1 _ (by omega), z2 _ (by omega), z3 _ (by omega), z4 _ (by omega), z5 _ (by omega)]
    have := reg_read (S := S 1 0 0 n) (f := fun i => pJ i ++ pR i) (g := isJR) (dest := fun i => 286 + i) h0 r0 i hi (fun j _ hj => by simpa using hj)
    simp only [add_zero]; exact this
  · intro hz
    unfold xn
    rw [mk _ (by omega), part1_out, z0 _ (by omega), z2 _ (by omega), z3 _ (by omega), z4 _ (by omega), z5 _ (by omega)]
    have := cnt_read (S := S 1 1 0 n) (reset := isJR) (stp := commitStep) (dest := 302) h0 r1' (fun hz c => by rw [s1]; exact q1 hz c) (b01 ejr)
    rw [ite_eq_right (by rw [hz]; norm_num)] at this
    simp only [add_zero, zero_add]; exact this
  · intro hz
    unfold xj
    rw [mk _ (by omega), part1_out, z0 _ (by omega), z1 _ (by omega), z3 _ (by omega), z4 _ (by omega), z5 _ (by omega)]
    have := cnt_read (S := S 1 2 0 n) (reset := Chip.recStart) (stp := neg Chip.recStart ++ smul (-1) isText) (dest := 303) h0 r2 q2 (b01 ers)
    rw [ite_eq_right (by rw [hz]; norm_num)] at this
    simp only [add_zero, zero_add]; exact this
  · intro hz
    unfold xv
    rw [mk _ (by omega), part1_out, z0 _ (by omega), z1 _ (by omega), z2 _ (by omega), z4 _ (by omega), z5 _ (by omega)]
    have := cnt_read (S := S 1 3 0 n) (reset := Chip.vReset) (stp := neg Chip.vReset ++ smul (-1) isText) (dest := 304) h0 r3 q3 (b01 evr)
    rw [ite_eq_right (by rw [hz]; norm_num)] at this
    simp only [add_zero, zero_add]; exact this
  · unfold running
    rw [mk _ (by omega), part1_out, z0 _ (by omega), z1 _ (by omega), z2 _ (by omega), z3 _ (by omega), z5 _ (by omega)]
    have := reg_read (S := S 1 4 0 n) (f := fun _ => isGO) (g := isGO ++ isHALT) (dest := fun _ => 437) (m := 1) h0 r4 0 (by norm_num) (fun j hj _ => by omega)
    simp only [add_zero, zero_add]
    refine this.trans (B_congr ?_)
    by_cases hc : (c.next (tok n)).run = true <;> simp [hc]
  · unfold armed Bool01
    rw [mk _ (by omega), part1_out, z0 _ (by omega), z1 _ (by omega), z2 _ (by omega), z3 _ (by omega), z4 _ (by omega)]
    simp only [zero_add]
    rcases r5' with r5' | ⟨ar, r5'⟩
    · left; exact reg_read_empty h0 r5' 438
    · have := reg_read (S := S 1 5 0 n) (f := fun _ => isTCO) (g := isTCO ++ isTCC) (dest := fun _ => 438) (m := 1) h0 r5' 0 (by norm_num) (fun j hj _ => by omega)
      rw [this]
      by_cases hc : ar.testBit 0 = true
      · right; exact B_true hc
      · left; exact B_false hc

end

end Chip
