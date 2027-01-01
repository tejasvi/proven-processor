/-
Chip.NetTrace: a run of the eleven layers in exact arithmetic is a run of the named circuit.  The finite facts about the stored numbers that this needs are
collected in `DataOk`; the kernel confirms them in the modules of `Check`.
-/
import Chip.NetHeads
import Chip.Trace

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### finite checks -/

/-- like `chkTrans`, but the columns `clr` may be emptied -/
def chkTransC (T : Tabs) (clr : ℕ → Bool) (l : ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let v := T.own (l + 1) lo
    let u := T.own l lo
    (Nat.beq u 4095 || (Nat.ble (T.level u) l && Nat.beq (T.slot u) lo && Nat.blt 0 u && Nat.blt u 4095)) &&
    (bif clr lo then Nat.beq v 4095 else
      (Nat.beq v u || (Nat.beq (T.level v) (l + 1) && Nat.beq (T.slot v) lo && Nat.blt 0 v && Nat.blt v 4095))) && chkTransC T clr l (lo + 1) n

theorem chkTransC_sound {T : Tabs} {clr : ℕ → Bool} {l lo n : ℕ} (h : chkTransC T clr l lo n = true) (s : ℕ) (h1 : lo ≤ s) (h2 : s < lo + n) :
    (T.own l s = 4095 ∨ (T.level (T.own l s) ≤ l ∧ T.slot (T.own l s) = s ∧ 0 < T.own l s ∧ T.own l s < 4095)) ∧
    (clr s = true → T.own (l + 1) s = 4095) ∧
    (clr s = false → T.own (l + 1) s = T.own l s ∨
      (T.level (T.own (l + 1) s) = l + 1 ∧ T.slot (T.own (l + 1) s) = s ∧ 0 < T.own (l + 1) s ∧ T.own (l + 1) s < 4095)) := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [chkTransC, Bool.and_eq_true] at h
    obtain ⟨⟨a, b⟩, c⟩ := h
    by_cases hs : s = lo
    · subst hs
      simp only [Bool.or_eq_true, Bool.and_eq_true] at a
      refine ⟨?_, fun hc => ?_, fun hc => ?_⟩
      · rcases a with a | ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
        · exact Or.inl (Nat.eq_of_beq_eq_true a)
        · exact Or.inr ⟨Nat.le_of_ble_eq_true a1, Nat.eq_of_beq_eq_true a2, by simpa [Nat.blt_eq] using a3, by simpa [Nat.blt_eq] using a4⟩
      · rw [hc, Bool.cond_true] at b; exact Nat.eq_of_beq_eq_true b
      · rw [hc, Bool.cond_false] at b
        simp only [Bool.or_eq_true, Bool.and_eq_true] at b
        rcases b with b | ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
        · exact Or.inl (Nat.eq_of_beq_eq_true b)
        · exact Or.inr ⟨Nat.eq_of_beq_eq_true a1, Nat.eq_of_beq_eq_true a2, by simpa [Nat.blt_eq] using a3, by simpa [Nat.blt_eq] using a4⟩
    · exact ih c (by omega) (by omega)

/-- the columns of the token's own code, which the first layer empties -/
def codeCol (l s : ℕ) : Bool := Nat.beq l 2 && Nat.ble 194 s && Nat.blt s 215
theorem codeCol_true {l s : ℕ} (h : codeCol l s = true) : l = 2 ∧ 194 ≤ s ∧ s < 215 := by
  unfold codeCol at h; simp only [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2, by simpa [Nat.blt_eq] using h.2⟩
theorem codeCol_off {l s : ℕ} (h : ¬(194 ≤ s ∧ s < 215)) : codeCol l s = false := by
  cases hc : codeCol l s
  · rfl
  · exact absurd (codeCol_true hc).2 h
theorem codeCol_on {s : ℕ} (h : 194 ≤ s ∧ s < 215) : codeCol 2 s = true := by
  unfold codeCol; simp only [Bool.and_eq_true]
  exact ⟨⟨rfl, Nat.ble_eq.mpr h.1⟩, by rw [Nat.blt_eq]; exact h.2⟩

/-- two stored units that together take the number of column `s` away, whatever it is -/
def chkPair (s : ℕ) (r r' : Raw) : Bool :=
  Nat.beq r.out s && Nat.beq r'.out s && (ival r.c == -1 * 2 ^ 133) && (ival r'.c == 1 * 2 ^ 133) &&
    match r.up, r'.up, r.gate, r'.gate with
    | [(a, b)], [(a', b')], [(d, e)], [(d', e')] => Nat.beq a 0 && Nat.beq a' 0 && Nat.beq d s && Nat.beq d' s && (1024 * ival b == 2 ^ 133) &&
        (1024 * ival b' == 2 ^ 133) && (ival e == 2 ^ 177) && (ival e' == -2 ^ 177)
    | _, _, _, _ => false

/-- pairs of units for the columns `lo, lo + 1, …` -/
def chkPairs (lo : ℕ) : List Raw → Bool
  | [] => true
  | r :: r' :: rs => chkPair lo r r' && chkPairs (lo + 1) rs
  | _ => false

theorem chkPair_sound {x : Col} (hx : x 0 = 2 ^ 40) {s : ℕ} {r r' : Raw} (h : chkPair s r r' = true) : r.out = s ∧ r'.out = s ∧ rawU x r + rawU x r' = -x s := by
  unfold chkPair at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨a, a'⟩, c⟩, c'⟩, h⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true a', ?_⟩
  split at h
  · rename_i a b a' b' d e d' e' h1 h2 h3 h4
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := h
    have q1 := Nat.eq_of_beq_eq_true g1
    have q2 := Nat.eq_of_beq_eq_true g2
    have q3 := Nat.eq_of_beq_eq_true g3
    have q4 := Nat.eq_of_beq_eq_true g4
    subst q1; subst q2; subst q3
    have vb : val16 b = 1 / 1024 := by
      have : (1024 * (ival b : ℚ)) = 2 ^ 133 := by exact_mod_cast g5
      unfold val16; rw [div_eq_div_iff (by positivity) (by norm_num)]; linarith
    have vb' : val16 b' = 1 / 1024 := by
      have : (1024 * (ival b' : ℚ)) = 2 ^ 133 := by exact_mod_cast g6
      unfold val16; rw [div_eq_div_iff (by positivity) (by norm_num)]; linarith
    have ve : val16 e = 2 ^ 44 := by unfold val16; rw [g7]; push_cast; norm_num
    have ve' : val16 e' = -2 ^ 44 := by unfold val16; rw [g8]; push_cast; norm_num
    unfold rawU
    rw [h1, h2, h3, h4]
    simp only [rdot, add_zero]
    have v1 : val16 r.c = -1 := by have := val16_int c; simpa using this
    have v2 : val16 r'.c = 1 := by have := val16_int c'; simpa using this
    rw [v1, v2, vb, vb', ve, ve', hx, q4]
    have k : (2 : ℚ) ^ 44 * (x d / 2 ^ 37) = 128 * x d := by ring
    have k' : -(2 : ℚ) ^ 44 * (x d / 2 ^ 37) = 128 * (-x d) := by ring
    rw [k, k']
    rcases le_total 0 (x d) with hd | hd
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; norm_num; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; norm_num; ring
  · simp at h

theorem chkPairs_sound {x : Col} (hx : x 0 = 2 ^ 40) (rs : List Raw) (lo : ℕ) (h : chkPairs lo rs = true) (s : ℕ) :
    rawMlp rs x s = if lo ≤ s ∧ s < lo + rs.length / 2 then -x s else 0 := by
  induction rs using List.twoStepInduction generalizing lo with
  | nil => simp [rawMlp]
  | singleton r => simp [chkPairs] at h
  | cons_cons r r' rs ih _ =>
    simp only [chkPairs, Bool.and_eq_true] at h
    obtain ⟨a, b, c⟩ := chkPair_sound hx h.1
    unfold rawMlp; unfold rawMlp
    rw [ih (lo + 1) h.2, a, b]
    have len : (r :: r' :: rs).length / 2 = rs.length / 2 + 1 := by simp; omega
    rw [len]
    by_cases hs : lo = s
    · subst hs
      rw [show Nat.beq lo lo = true from Nat.beq_refl lo, Bool.cond_true, Bool.cond_true, ite_eq_right (by omega), ite_eq_left (by omega), ← c]; ring
    · have : Nat.beq lo s = false := by
        cases hb : Nat.beq lo s
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hs
      rw [this, Bool.cond_false, Bool.cond_false, zero_add, zero_add]
      by_cases h' : lo + 1 ≤ s ∧ s < lo + 1 + rs.length / 2
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)]

/-- every output of a named head goes to the column of its value, which gets its value in this part -/
def chkMade (T : Tabs) (l : ℕ) (hs : List HD) : Bool :=
  hs.all fun h => small h && h.vh.all fun v => !v.out.isEmpty && v.out.all fun o =>
    Nat.ble 62 (T.slot o.2.1) && Nat.blt (T.slot o.2.1) 1408 && Nat.beq (T.level o.2.1) (l + 1) && Nat.beq (T.own (l + 1) (T.slot o.2.1)) o.2.1

theorem chkMade_sound {T : Tabs} {l : ℕ} {hs : List HD} (h : chkMade T l hs = true) : ∀ g ∈ hs, small g = true ∧ ∀ v ∈ g.vh, v.out ≠ [] ∧
    ∀ o ∈ v.out, 62 ≤ T.slot o.2.1 ∧ T.slot o.2.1 < 1408 ∧ T.level o.2.1 = l + 1 ∧ T.own (l + 1) (T.slot o.2.1) = o.2.1 := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true] at this
  refine ⟨this.1, fun v hv => ?_⟩
  have := List.all_eq_true.mp this.2 v hv
  simp only [Bool.and_eq_true] at this
  refine ⟨fun e => by rw [e] at this; simp at this, fun o ho => ?_⟩
  have := List.all_eq_true.mp this.2 o ho
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := this
  exact ⟨Nat.le_of_ble_eq_true a, by simpa [Nat.blt_eq] using b, Nat.eq_of_beq_eq_true c, Nat.eq_of_beq_eq_true d⟩

/-- the front of the units of part 2: the units of its nodes; behind them stand the pairs that empty the code columns -/
def front2 : List Raw := (ff 2).take 315
def back2 : List Raw := (ff 2).drop 315
/-- the units of the nodes of part `l` -/
def ffn (l : ℕ) : List Raw := if l = 2 then front2 else ff l

/-- the finite facts about the stored numbers -/
structure DataOk : Prop where
  trans : ∀ l, 1 ≤ l → l < 22 → chkTransC T0 (codeCol l) l 62 1346 = true
  outs : ∀ l, 1 ≤ l → l < 22 → l % 2 = 0 → chkOuts T0 l (ffn l) = true
  nodes : ∀ l, 1 ≤ l → l < 22 → l % 2 = 0 → chkNodes (T0.own l) T0.slot T0.old (nodesOf l) (ffn l) = true
  ids : ∀ l, 1 ≤ l → l < 22 → l % 2 = 0 → chkIds T0 l 0 (nodesOf l) = true
  back : chkPairs 194 back2 = true ∧ back2.length = 42
  lev : T0.level 4095 = 0
  heads : ∀ l, l < 22 → l % 2 = 1 → List.Forall₂ (fun h rs => chkRows (T0.own l) T0.slot (hdRows h) rs = true) (headsOf l) (hd l)
  made : ∀ l, l < 22 → l % 2 = 1 → chkMade T0 l (headsOf l) = true
  tokv : ∀ v, v < 286 → v ≠ 0 → T0.level v ≤ 1
  dest : ∀ l v, madeBy l v → l < 22 ∧ l % 2 = 1 ∧ 0 < v ∧ v < 4095 ∧ T0.level v = l + 1 ∧ T0.own (l + 1) (T0.slot v) = v ∧ T0.own l (T0.slot v) = 4095 ∧ 62 ≤ T0.slot v
  dest7 : ∀ b, b < 4 → T0.level (562 + b) = 8 ∧ T0.own 8 (T0.slot (562 + b)) = 562 + b ∧ T0.own 7 (T0.slot (562 + b)) = 2918 + b ∧ 62 ≤ T0.slot (562 + b)
  dest15 : ∀ i, i < 32 → T0.level (2689 + i) = 16 ∧ T0.own 16 (T0.slot (2689 + i)) = 2689 + i ∧ T0.own 15 (T0.slot (2689 + i)) = 2922 + i ∧ 62 ≤ T0.slot (2689 + i)

theorem chkHeads_sound {own slot : ℕ → ℕ} {hs : List HD} {ls : List (List (ℕ × ℕ))} (h : chkHeads own slot hs ls = true) :
    List.Forall₂ (fun h rs => chkRows own slot (hdRows h) rs = true) hs (ls.map unpackRows) := by
  induction hs generalizing ls with
  | nil => cases ls with
    | nil => exact .nil
    | cons l ls => simp [chkHeads] at h
  | cons g hs ih => cases ls with
    | nil => simp [chkHeads] at h
    | cons l ls =>
      simp only [chkHeads, Bool.and_eq_true] at h
      exact .cons h.1 (ih h.2)

/-! ### what the attention parts add -/

section
variable {own slot : ℕ → ℕ} {x : ℕ → Col} {σ : Vals} {n : ℕ}

theorem numbered_cons {α β : Type} (F : ℕ → α → β) (k : ℕ) (a : α) (l : List α) : numbered F k (a :: l) = F k a :: numbered F (k + 1) l := rfl

/-- the key heads together add to the column of a value what the named heads add to the value -/
theorem attR_eq (H : ∀ k, k < 4 → Agree own (x (n - k)) (σ (n - k))) {hs : List HD} {rss : List (List RRow)}
    (hr : List.Forall₂ (fun h rs => chkRows own slot (hdRows h) rs = true) hs rss) (hsm : ∀ h ∈ hs, small h = true) (S : ℕ → ℕ → St) {d : ℕ}
    (inj : ∀ h ∈ hs, ∀ v ∈ h.vh, ∀ o ∈ v.out, slot o.2.1 = slot d → o.2.1 = d) : attR x n rss S (slot d) = partOut σ n hs S d := by
  unfold attR partOut
  have key : ∀ k, (numbered (fun j h => addR x n h 0 (S j 0) (slot d) + addR x n h 1 (S j 1) (slot d)) k rss).sum =
      (numbered (fun j (h : HD) => hdOut σ n h (S j) d) k hs).sum := by
   induction hr with
   | nil => intro k; rfl
   | @cons h rs hs rss hr hrs ih =>
    intro k
    rw [numbered_cons, numbered_cons, List.sum_cons, List.sum_cons, ih (fun h hh => hsm h (List.mem_cons_of_mem _ hh)) (fun h hh => inj h (List.mem_cons_of_mem _ hh))]
    congr 1
    have sm := hsm h List.mem_cons_self
    have hl : h.vh.length = 1 ∨ h.vh.length = 2 := by
      have := sm; unfold small at this; simp only [Bool.or_eq_true] at this
      exact this.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    rcases hl with hl | hl
    · obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hl
      have k11 := no_second sm hr hl
      have a0 := addR_eq H sm hr (w := 0) (v := v) (by rw [hv]; rfl) (by omega) (S k 0) (inj h List.mem_cons_self v (by rw [hv]; simp))
      have a1 : addR x n rs 1 (S k 1) (slot d) = 0 := by unfold addR; rw [show 10 + 1 = 11 from rfl, k11]; rfl
      rw [a0, a1, add_zero]
      unfold hdOut; rw [hv]; simp [numbered]
    · obtain ⟨v, v', hv⟩ := List.length_eq_two.mp hl
      have a0 := addR_eq H sm hr (w := 0) (v := v) (by rw [hv]; rfl) (by omega) (S k 0) (inj h List.mem_cons_self v (by rw [hv]; simp))
      have a1 := addR_eq H sm hr (w := 1) (v := v') (by rw [hv]; rfl) (by omega) (S k 1) (inj h List.mem_cons_self v' (by rw [hv]; simp))
      rw [a0, a1]
      unfold hdOut; rw [hv]; simp [numbered]
  exact key 0

/-- key heads add nothing to a column that none of their output rows writes -/
theorem attR_none (rss : List (List RRow)) (S : ℕ → ℕ → St) (s : ℕ) (h : ¬writes rss s) : attR x n rss S s = 0 := by
  have z : ∀ rs ∈ rss, ∀ w, w < 2 → ∀ S : St, addR x n rs w S s = 0 := by
    intro rs hrs w hw S
    unfold addR
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    exact ite_eq_right fun hh => h ⟨rs, hrs, w, hw, r, hr, e, he, hh⟩
  unfold attR
  have key : ∀ k, (numbered (fun j h => addR x n h 0 (S j 0) s + addR x n h 1 (S j 1) s) k rss).sum = 0 := by
    clear h
    induction rss with
    | nil => intro k; rfl
    | cons rs rss ih =>
      intro k
      rw [numbered_cons, List.sum_cons, ih (fun rs h => z rs (List.mem_cons_of_mem _ h)), z rs List.mem_cons_self 0 (by omega), z rs List.mem_cons_self 1 (by omega)]; simp
  exact key 0

/-- the columns that are written belong to named outputs -/
theorem writes_sound {hs : List HD} {rss : List (List RRow)} (hr : List.Forall₂ (fun h rs => chkRows own slot (hdRows h) rs = true) hs rss)
    (hsm : ∀ h ∈ hs, small h = true) {s : ℕ} (h : writes rss s) : ∃ g ∈ hs, ∃ v ∈ g.vh, ∃ o ∈ v.out, s = slot o.2.1 := by
  obtain ⟨rs, hrs, w, hw, r, hr', e, he, rfl⟩ := h
  induction hr with
  | nil => simp at hrs
  | @cons g rs' hs rss hg hrs' ih =>
    rcases List.mem_cons.mp hrs with rfl | hrs
    · have sm := hsm g List.mem_cons_self
      have hl : g.vh.length = 1 ∨ g.vh.length = 2 := by
        have := sm; unfold small at this; simp only [Bool.or_eq_true] at this
        exact this.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
      have : w < g.vh.length := by
        by_contra hh
        have h1 : g.vh.length = 1 := by omega
        have h2 : w = 1 := by omega
        subst h2
        rw [show 10 + 1 = 11 from rfl, no_second sm hg h1] at hr'; simp at hr'
      obtain ⟨o, ho, e'⟩ := writes_named sm hg (List.getElem?_eq_getElem this) hw hr' he
      exact ⟨g, List.mem_cons_self, _, List.getElem_mem this, o, ho, e'⟩
    · obtain ⟨g', hg', r⟩ := ih (fun h hh => hsm h (List.mem_cons_of_mem _ hh)) hrs
      exact ⟨g', List.mem_cons_of_mem _ hg', r⟩

end

/-! ### the columns hold the named values -/

/-- what is asked of the vocabulary row of any token: the constant columns, and nothing in the columns that hold no value of a token -/
structure RowBase (r : Col) : Prop where
  cst : ∀ s, s < 62 → r s = 2 ^ 40
  empty : ∀ s, 62 ≤ s → T0.own 1 s = 4095 → r s = 0

section
variable {row : Col} {y : ℕ → Col} (D : DataOk) (E : Early row y) (hrow : RowBase row)
include D

theorem heads_small {l : ℕ} (hl : l < 22) (e : l % 2 = 1) : ∀ h ∈ headsOf l, small h = true := fun h hh => (chkMade_sound (D.made l hl e) h hh).1

include E

/-- an attention part keeps every column that gets no new value -/
theorem att_keep {l : ℕ} (h1 : 1 ≤ l) (hl : l < 22) (e : l % 2 = 1) {s : ℕ} (hs : s < 62 ∨ T0.own (l + 1) s = T0.own l s) : y (l + 1) s = y l s := by
  have nw : ¬writes (hd l) s := by
    intro hw
    obtain ⟨g, hg, v, hv, o, ho, hse⟩ := writes_sound (D.heads l hl e) (heads_small D hl e) hw
    obtain ⟨a, b, c, d⟩ := ((chkMade_sound (D.made l hl e) g hg).2 v hv).2 o ho
    rw [← hse] at a b d
    rcases hs with hs | hs
    · omega
    · rw [d] at hs
      rcases (chkTransC_sound (D.trans l h1 hl) s a (by omega)).1 with h | ⟨p, _⟩
      · rw [h] at hs; rw [hs, D.lev] at c; omega
      · rw [← hs, c] at p; omega
  exact E.att l (by omega) e s nw

/-- a feed-forward part: its nodes' units, and in part 2 the units that empty the code columns -/
theorem ff_split {l : ℕ} (h1 : 1 ≤ l) (hl : l < 22) (e : l % 2 = 0) (h0 : y l 0 = 2 ^ 40) (s : ℕ) :
    y (l + 1) s = y l s + rawMlp (ffn l) (y l) s + if codeCol l s = true then -y l s else 0 := by
  rw [E.ff l h1 (by omega) e s]
  unfold ffn
  by_cases h2 : l = 2
  · subst h2
    rw [ite_eq_left rfl]
    have : ff 2 = front2 ++ back2 := (List.take_append_drop 315 (ff 2)).symm
    rw [this, rawMlp_append, chkPairs_sound h0 _ _ D.back.1, D.back.2, add_assoc]
    congr 2
    by_cases hc : 194 ≤ s ∧ s < 194 + 42 / 2
    · rw [ite_eq_left hc, ite_eq_left (codeCol_on (by omega))]
    · rw [ite_eq_right hc, ite_eq_right (by rw [codeCol_off (by omega)]; simp)]
  · rw [ite_eq_right h2, ite_eq_right fun h => h2 (codeCol_true h).1]; ring

include hrow

/-- at a token, before every part, the columns hold the named values -/
theorem tok_holds (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ 22) : Holds (T0.own l) (y l) (sig T0 y 1) := by
  have one : sig T0 y 1 0 = 1 := by simp [sig]
  have zer : sig T0 y 1 4095 = 0 := by simp [sig]
  induction l, h1 using Nat.le_induction with
  | base =>
    refine ⟨one, fun s hs => by rw [E.emb]; exact hrow.cst s hs, fun s hs => ?_⟩
    by_cases hf : 1408 ≤ s
    · rw [T0_far _ _ hf, zer, E.emb]; exact hrow.empty s hs (T0_far _ _ hf)
    · rcases (chkTransC_sound (D.trans 1 le_rfl (by omega)) s hs (by omega)).1 with h | ⟨a, b, c, d⟩
      · rw [h, zer, E.emb]; exact hrow.empty s hs h
      · unfold sig
        rw [ite_eq_right (by omega), ite_eq_right (by omega), b, max_eq_right a]
  | succ l h1 ih =>
    have H := ih (by omega)
    have hl : l < 22 := by omega
    have h0 : y l 0 = 2 ^ 40 := H.cst 0 (by norm_num)
    -- a column that keeps its value is not written
    have keep : ∀ s, codeCol l s = false → (s < 62 ∨ T0.own (l + 1) s = T0.own l s) → y (l + 1) s = y l s := by
      intro s hc hs
      rcases Nat.mod_two_eq_zero_or_one l with e | e
      · rw [ff_split D E h1 hl e h0 s, hc, rawMlp_zero, add_zero]; · simp
        intro r hr he
        obtain ⟨a, b, c⟩ := chkOuts_sound (D.outs l h1 hl e) r hr
        rw [he] at a b c
        rcases hs with hs | hs
        · omega
        · rw [hs] at c
          rcases (chkTransC_sound (D.trans l h1 hl) s a (by omega)).1 with h | ⟨p, _⟩
          · rw [h, D.lev] at c; omega
          · omega
      · exact att_keep D E h1 hl e hs
    have small62 : ∀ s, s < 62 → codeCol l s = false := fun s hs => codeCol_off (by omega)
    refine ⟨one, fun s hs => by rw [keep s (small62 s hs) (Or.inl hs)]; exact H.cst s hs, fun s hs => ?_⟩
    by_cases hf : 1408 ≤ s
    · have e1 := T0_far (l + 1) s hf
      have e2 := T0_far l s hf
      have hc : codeCol l s = false := codeCol_off (by omega)
      rw [keep s hc (Or.inr (by rw [e1, e2])), H.col s hs, e1, e2]
    · obtain ⟨_, q2, q3⟩ := chkTransC_sound (D.trans l h1 hl) s hs (by omega)
      cases hc : codeCol l s
      · rcases q3 hc with h | ⟨a, b, c, d⟩
        · rw [keep s hc (Or.inr h), H.col s hs, h]
        · unfold sig
          rw [ite_eq_right (by omega), ite_eq_right (by omega), a, b, max_eq_left (by omega)]
      · have hl2 : l = 2 := (codeCol_true hc).1
        subst hl2
        rw [q2 hc, zer, ff_split D E h1 hl (by norm_num) h0 s, ite_eq_left hc, rawMlp_zero, add_zero, add_neg_cancel]
        intro r hr he
        obtain ⟨a, b, c⟩ := chkOuts_sound (D.outs 2 h1 hl (by norm_num)) r hr
        rw [he, q2 hc, D.lev] at c; omega

/-- at a token, every value that a feed-forward part defines is what its units compute -/
theorem tok_eqns (l : ℕ) (h1 : 1 ≤ l) (hl : l < 22) (e : l % 2 = 0) : Eqns (sig T0 y 1) (nodesOf l) := by
  have H := tok_holds D E hrow l h1 (by omega)
  have h0 : y l 0 = 2 ^ 40 := H.cst 0 (by norm_num)
  obtain ⟨g1, g2⟩ := chkNodes_sound H (nodesOf l) (ffn l) (D.nodes l h1 hl e)
  intro d hd
  obtain ⟨a1, a2, a3, a4, a5⟩ := chkIds_sound (D.ids l h1 hl e) d hd
  obtain ⟨b1, b2⟩ := g2 d hd
  have zer : sig T0 y 1 4095 = 0 := by simp [sig]
  have e1 : sig T0 y 1 d.d = y (l + 1) (T0.slot d.d) := by
    unfold sig
    rw [ite_eq_right (by omega), ite_eq_right (by omega), a3, max_eq_left (by omega)]
  have nc : codeCol l (T0.slot d.d) = false := by
    cases hc : codeCol l (T0.slot d.d)
    · rfl
    · have hs : T0.slot d.d < 1408 := by have := (codeCol_true hc).2.2; omega
      have := (chkTransC_sound (D.trans l h1 hl) _ b1 (by omega)).2.1 hc
      omega
  unfold Eqn
  rw [e1, ff_split D E h1 hl e h0, nc, g1, deltas_one (D.ids l h1 hl e) _ d hd, H.col _ b1, b2, a5]
  unfold delta
  by_cases ho : T0.old d.d = 0
  · rw [ite_eq_left ho, ite_eq_left ho, zer]; simp
  · rw [ite_eq_right ho, ite_eq_right ho]; simp

omit hrow in
/-- the values of the vocabulary row -/
theorem tok_row {v : ℕ} (hv : v < 286) (h0 : v ≠ 0) : sig T0 y 1 v = row (T0.slot v) := by
  unfold sig
  rw [ite_eq_right h0, ite_eq_right (by omega), max_eq_right (D.tokv v hv h0), E.emb]

end

/-! ### a run -/

open Classical in
/-- the named values of a position; all 0 where there is no token -/
noncomputable def sigN (x : ℕ → ℕ → Col) : Vals := fun n => if Silent x n then fun _ => 0 else sig T0 (x n) 1

section
variable {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (D : DataOk) (N : Net row x S) (hrow : ∀ n, 3 ≤ n → RowBase (row n))
  (hbef : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v))
include N

/-- from the start token on, every position is a token -/
theorem net_early {n : ℕ} (hn : 3 ≤ n) : Early (row n) (x n) :=
  ⟨(N.at' n hn).emb, (N.at' n hn).ff, fun l hl e s hs => by rw [(N.at' n hn).att l hl e s, attR_none _ _ _ hs, add_zero]⟩

include hrow in
theorem net_loud {n : ℕ} (hn : 3 ≤ n) : ¬Silent x n := by
  intro h
  have := h 1 0
  rw [(N.at' n hn).emb, (hrow n hn).cst 0 (by norm_num)] at this; norm_num at this

include hrow in
theorem sigN_at {n : ℕ} (hn : 3 ≤ n) : sigN x n = sig T0 (x n) 1 := by unfold sigN; rw [ite_eq_right (net_loud N hrow hn)]

include D hrow hbef in
/-- at every position the stored rows have the values of the named forms -/
theorem net_agree (n l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ 22) : Agree (T0.own l) (x n l) (sigN x n) := by
  by_cases h : Silent x n
  · exact agree_zero (fun s => h l s) (fun v => by unfold sigN; rw [ite_eq_left h])
  · have e : sigN x n = sig T0 (x n) 1 := by unfold sigN; rw [ite_eq_right h]
    rw [e]
    by_cases hn : 3 ≤ n
    · exact (tok_holds D (net_early N hn) (hrow n hn) l h1 h2).agree
    · rcases N.before n (by omega) with h' | h'
      · exact absurd h' h
      · exact (tok_holds D h' (hbef n (by omega) h).1 l h1 h2).agree

include D hrow hbef in
/-- the value that an attention part writes: the value that stood in its column, plus what the named heads add -/
theorem net_made (n : ℕ) (hn : 3 ≤ n) {l : ℕ} (hl : l < 22) (e : l % 2 = 1) {d : ℕ} (hd : 0 < d) (hd' : d < 4095) (h1 : T0.level d = l + 1)
    (h2 : T0.own (l + 1) (T0.slot d) = d) (h3 : 62 ≤ T0.slot d) :
    sigN x n d = sigN x n (T0.own l (T0.slot d)) + partOut (sigN x) n (headsOf l) (fun j w => S l j w n) d := by
  have H := tok_holds D (net_early N hn) (hrow n hn) l (by omega) (by omega)
  have e1 : sig T0 (x n) 1 d = x n (l + 1) (T0.slot d) := by
    unfold sig
    rw [ite_eq_right (by omega), ite_eq_right (by omega), h1, max_eq_left (by omega)]
  have inj : ∀ h ∈ headsOf l, ∀ v ∈ h.vh, ∀ o ∈ v.out, T0.slot o.2.1 = T0.slot d → o.2.1 = d := by
    intro h hh v hv o ho hs
    have := ((chkMade_sound (D.made l hl e) h hh).2 v hv).2 o ho
    rw [hs, h2] at this; exact this.2.2.2.symm
  have A := attR_eq (own := T0.own l) (x := fun m => x m l) (σ := sigN x) (fun k hk => net_agree D N hrow hbef (n - k) l (by omega) (by omega)) (D.heads l hl e)
    (heads_small D hl e) (fun j w => S l j w n) inj
  rw [← A, sigN_at N hrow hn, e1, (N.at' n hn).att l (by omega) e, H.col _ h3]

include D hrow hbef in
/-- A run of the eleven layers is a run of the named circuit. -/
theorem net_trace {tok : ℕ → Tok} (go : tok 3 = ⟨M.fGO, 0⟩) (hf : ∀ n, 3 ≤ n → ∀ v, v < 286 → v ≠ 0 → row n (T0.slot v) = feat (tok n) v) :
    Trace tok (sigN x) S := by
  have one : ∀ n, 3 ≤ n → sigN x n 0 = 1 := fun n hn => by rw [sigN_at N hrow hn]; simp [sig]
  refine
    { go := go
      start := fun n hn => ?_
      feat := fun n hn v hv => ?_
      code := fun n hn v hv => by
        rw [sigN_at N hrow hn, tok_row D (net_early N hn) (by omega) (by omega), hf n hn v (by omega) (by omega)]
      ff := fun n hn l => ?_
      state := fun n hn l j w h hh v hv => ?_
      made := fun n hn l v hv => ?_
      rom := fun n hn b hb => ?_
      ram := fun n hn i hi => ?_ }
  · by_cases h : Silent x n
    · left; intro v _ _; unfold sigN; rw [ite_eq_left h]
    · obtain ⟨B0, B⟩ := hbef n hn h
      have E : Early (row n) (x n) := by
        rcases N.before n hn with h' | h'
        · exact absurd h' h
        · exact h'
      have e : sigN x n = sig T0 (x n) 1 := by unfold sigN; rw [ite_eq_right h]
      have d : ∀ v, 1 ≤ v → v < 132 → sigN x n v = (fun v => if v = 0 then 1 else row n (T0.slot v)) v := by
        intro v h0 h1
        rw [e, tok_row D E (by omega) (by omega)]; simp only [show ¬v = 0 by omega, ite_false]
      rcases B with B | ⟨t, B⟩
      · left; intro v h1 h2; rw [d v h1 h2]; exact B v h1 h2
      · right; exact ⟨t, fun v h1 h2 => by rw [d v h1 h2]; exact B v h1 h2⟩
  · by_cases h0 : v = 0
    · subst h0; rw [one n hn]; simp [Chip.feat]
    · rw [sigN_at N hrow hn, tok_row D (net_early N hn) hv.1 h0, hf n hn v hv.1 h0]
  · by_cases h : 1 ≤ l ∧ l < 22 ∧ l % 2 = 0
    · rw [sigN_at N hrow hn]; exact tok_eqns D (net_early N hn) (hrow n hn) l h.1 h.2.1 h.2.2
    · have : nodesOf l = [] := by
        unfold nodesOf; split <;> first | rfl | (exfalso; revert h; norm_num)
      rw [this]; intro d hd; simp at hd
  · -- the states
    have hl : l < 22 ∧ l % 2 = 1 := by
      by_contra hc
      have : headsOf l = [] := by unfold headsOf; split <;> first | rfl | (exfalso; revert hc; norm_num)
      rw [this] at hh; simp at hh
    have F := D.heads l hl.1 hl.2
    have hj : j < (headsOf l).length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at hh; simp at hh
    have hj' : j < (hd l).length := by rw [← F.length_eq]; exact hj
    have hh' : (headsOf l)[j] = h := by rw [List.getElem?_eq_getElem hj] at hh; simpa using hh
    have ck : chkRows (T0.own l) T0.slot (hdRows h) (hd l)[j] = true := by
      have := List.forall₂_iff_get.mp F
      have := this.2 j hj hj'
      simpa [hh'] using this
    have hm : h ∈ headsOf l := by rw [← hh']; exact List.getElem_mem hj
    obtain ⟨sm, mv⟩ := chkMade_sound (D.made l hl.1 hl.2) h hm
    have hw : w < 2 := by
      have hw' : w < h.vh.length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at hv; simp at hv
      unfold small at sm; simp only [Bool.or_eq_true] at sm
      rcases sm with sm | sm
      · have := Nat.eq_of_beq_eq_true sm; omega
      · have := Nat.eq_of_beq_eq_true sm; omega
    have hv' : v ∈ h.vh := List.mem_of_getElem? hv
    have ne : kind (10 + w) (hd l)[j] ≠ [] := by
      intro hk
      have K := kind_ok (chkRows_sound ck) (10 + w)
      rw [(kindN_hd h sm).2.2.1 w v hv _ (by omega), (kindN_vh w hw v).2.2.2.2.1, hk] at K
      have := K.length_eq
      simp at this; exact (mv v hv').1 this
    rw [(N.at' n hn).state l j _ (List.getElem?_eq_getElem hj') w hw ne]
    exact stepR_eq (fun k hk => net_agree D N hrow hbef (n - k) l (by omega) (by omega)) sm ck hv hw _
  · obtain ⟨a, b, c, c', e, f, g, h⟩ := D.dest l v hv
    rw [net_made D N hrow hbef n hn a b c c' e f h, g]
    have : sigN x n 4095 = 0 := by rw [sigN_at N hrow hn]; simp [sig]
    rw [this, zero_add]
  · obtain ⟨a, b, c, d⟩ := D.dest7 b hb
    rw [net_made D N hrow hbef n hn (l := 7) (by norm_num) (by norm_num) (by omega) (by omega) a b d, c]
  · obtain ⟨a, b, c, d⟩ := D.dest15 i hi
    rw [net_made D N hrow hbef n hn (l := 15) (by norm_num) (by norm_num) (by omega) (by omega) a b d, c]

end

end Chip
