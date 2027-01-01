/-
Chip.Step: from stored numbers to node equations.  A run is the sequence of residual streams of one position, one before each part of the
machine's layers.  Finite checks on tables show which column holds which value at which time; then every value satisfies the equation of
its node, in exact arithmetic.
-/
import Chip.Sem

open scoped BigOperators

namespace Chip

/-! ### what the stored units of a list of nodes add to a column -/

theorem eat_sound {own : ℕ → ℕ} {x : Col} {σ : Val} (H : Holds own x σ) (s : ℕ) (us : List U) (rs rs' : List Raw)
    (h : eat own s us rs = some rs') (t : ℕ) :
    rawMlp rs x t = (if s = t then evS σ us / 2 else 0) + rawMlp rs' x t := by
  induction us generalizing rs with
  | nil => simp only [eat, Option.some.injEq] at h; subst h; simp
  | cons u us ih =>
    cases rs with
    | nil => simp [eat] at h
    | cons r rs =>
      unfold eat at h
      cases hc : chkU own s u r
      · rw [hc] at h; simp at h
      · rw [hc, Bool.cond_true] at h
        obtain ⟨h1, h2⟩ := chkU_sound H hc
        rw [rawMlp, ih rs h, h2, h1, evS_cons]
        by_cases hst : s = t
        · subst hst
          have : Nat.beq s s = true := Nat.beq_refl s
          rw [this, ite_eq_left rfl, ite_eq_left rfl, Bool.cond_true]; ring
        · have : Nat.beq s t = false := by
            cases hb : Nat.beq s t
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb) hst
          rw [this, ite_eq_right hst, ite_eq_right hst, Bool.cond_false]; ring

/-- the change that a node makes to its column: its own value minus the value that stood there -/
def delta (σ : Val) (old : ℕ → ℕ) (n : Node) : ℚ := evS σ n.us / 2 - (if old n.d = 0 then 0 else σ (old n.d))

theorem evS_want {σ : Val} (h0 : σ 0 = 1) (o : ℕ) (us : List U) :
    evS σ (want o us) / 2 = evS σ us / 2 - (if o = 0 then 0 else σ o) := by
  unfold want
  cases h : Nat.beq o 0
  · have : o ≠ 0 := by intro hh; subst hh; simp at h
    rw [Bool.cond_false, evS_append, ite_eq_right this]
    simp only [evS_cons, evS_nil, evU, ev_dim, ev_cst σ h0]
    norm_num; ring
  · rw [Bool.cond_true, ite_eq_left (Nat.eq_of_beq_eq_true h)]; ring

/-- the sum of the changes of the nodes that write column `t` -/
def deltas (σ : Val) (slot old : ℕ → ℕ) : List Node → ℕ → ℚ
  | [], _ => 0
  | n :: ns, t => (if slot n.d = t then delta σ old n else 0) + deltas σ slot old ns t

theorem chkNodes_sound {own slot old : ℕ → ℕ} {x : Col} {σ : Val} (H : Holds own x σ) (ns : List Node) (rs : List Raw)
    (h : chkNodes own slot old ns rs = true) :
    (∀ t, rawMlp rs x t = deltas σ slot old ns t) ∧
      ∀ n ∈ ns, 62 ≤ slot n.d ∧ own (slot n.d) = (if old n.d = 0 then 4095 else old n.d) := by
  induction ns generalizing rs with
  | nil =>
    cases rs with
    | nil => simp [rawMlp, deltas]
    | cons r rs => simp [chkNodes] at h
  | cons n ns ih =>
    unfold chkNodes at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases he : eat own (slot n.d) (want (old n.d) n.us) rs with
    | none => rw [he] at h3; simp at h3
    | some rs' =>
      rw [he] at h3
      obtain ⟨g1, g2⟩ := ih rs' h3
      refine ⟨fun t => ?_, ?_⟩
      · rw [eat_sound H _ _ _ _ he t, g1 t, evS_want H.one]; rfl
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · refine ⟨Nat.le_of_ble_eq_true h1, ?_⟩
          have := Nat.eq_of_beq_eq_true h2
          rw [this]
          cases hb : Nat.beq (old m.d) 0
          · have : old m.d ≠ 0 := by intro hh; rw [hh] at hb; simp at hb
            rw [Bool.cond_false, ite_eq_right this]
          · rw [Bool.cond_true, ite_eq_left (Nat.eq_of_beq_eq_true hb)]; rfl
        · exact g2 m hm

/-! ### tables -/

/-- the tables of one circuit: column of a value, value that it replaces, first part before which it stands there, and the value in each column
before each part -/
structure Tabs where
  slot : ℕ → ℕ
  old : ℕ → ℕ
  level : ℕ → ℕ
  own : ℕ → ℕ → ℕ

/-- the numbers of the nodes grow, and before the next part each stands in its column for the first time -/
def chkIds (T : Tabs) (l : ℕ) : ℕ → List Node → Bool
  | _, [] => true
  | p, n :: ns => Nat.blt p n.d && Nat.blt n.d 4095 && Nat.beq (T.level n.d) (l + 1) && Nat.beq (T.own (l + 1) (T.slot n.d)) n.d &&
      Nat.beq n.sc 0 && chkIds T l n.d ns

theorem chkIds_sound {T : Tabs} {l p : ℕ} {ns : List Node} (h : chkIds T l p ns = true) :
    ∀ n ∈ ns, p < n.d ∧ n.d < 4095 ∧ T.level n.d = l + 1 ∧ T.own (l + 1) (T.slot n.d) = n.d ∧ n.sc = 0 := by
  induction ns generalizing p with
  | nil => simp
  | cons m ns ih =>
    simp only [chkIds, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := h
    intro n hn
    have a' : p < m.d := by simpa [Nat.blt_eq] using a
    have b' : m.d < 4095 := by simpa [Nat.blt_eq] using b
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨a', b', Nat.eq_of_beq_eq_true c, Nat.eq_of_beq_eq_true d, Nat.eq_of_beq_eq_true e⟩
    · obtain ⟨q1, q2⟩ := ih f n hn
      exact ⟨by omega, q2⟩

/-- if the numbers grow and every column names its value, only one node writes a column -/
theorem deltas_one {T : Tabs} {l p : ℕ} {ns : List Node} (h : chkIds T l p ns = true) (σ : Val) (n : Node) (hn : n ∈ ns) :
    deltas σ T.slot T.old ns (T.slot n.d) = delta σ T.old n := by
  induction ns generalizing p with
  | nil => simp at hn
  | cons m ns ih =>
    have hs := chkIds_sound h
    have ht : chkIds T l m.d ns = true := by
      simp only [chkIds, Bool.and_eq_true] at h; exact h.2
    have hs' := chkIds_sound ht
    unfold deltas
    rcases List.mem_cons.mp hn with rfl | hn'
    · rw [ite_eq_left rfl]
      have : deltas σ T.slot T.old ns (T.slot n.d) = 0 := by
        have : ∀ ms : List Node, (∀ m ∈ ms, m ∈ ns) → deltas σ T.slot T.old ms (T.slot n.d) = 0 := by
          intro ms
          induction ms with
          | nil => intro _; rfl
          | cons k ms ih2 =>
            intro hk
            unfold deltas
            rw [ih2 fun m hm => hk m (List.mem_cons_of_mem _ hm)]
            have hkn := hs' k (hk k List.mem_cons_self)
            rw [ite_eq_right]; · simp
            intro he
            have e1 := hkn.2.2.2.1
            have e2 := (hs n List.mem_cons_self).2.2.2.1
            rw [he, e2] at e1; omega
        exact this ns fun _ h => h
      rw [this]; ring
    · rw [ih ht hn', ite_eq_right]; · ring
      intro he
      have e1 := (hs m List.mem_cons_self).2.2.2.1
      have e2 := (hs' n hn').2.2.2.1
      have := (hs' n hn').1
      rw [he, e2] at e1; omega

/-- for the columns `lo … lo + n - 1`: between part `l` and the next one a column keeps its value or gets a new one that is placed there -/
def chkTrans (T : Tabs) (l : ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let v := T.own (l + 1) lo
    let u := T.own l lo
    (Nat.beq u 4095 || (Nat.ble (T.level u) l && Nat.beq (T.slot u) lo && Nat.blt 0 u && Nat.blt u 4095)) &&
    (Nat.beq v u || (Nat.beq (T.level v) (l + 1) && Nat.beq (T.slot v) lo && Nat.blt 0 v && Nat.blt v 4095)) && chkTrans T l (lo + 1) n

theorem chkTrans_sound {T : Tabs} {l lo n : ℕ} (h : chkTrans T l lo n = true) (s : ℕ) (h1 : lo ≤ s) (h2 : s < lo + n) :
    (T.own l s = 4095 ∨ (T.level (T.own l s) ≤ l ∧ T.slot (T.own l s) = s ∧ 0 < T.own l s ∧ T.own l s < 4095)) ∧
    (T.own (l + 1) s = T.own l s ∨
      (T.level (T.own (l + 1) s) = l + 1 ∧ T.slot (T.own (l + 1) s) = s ∧ 0 < T.own (l + 1) s ∧ T.own (l + 1) s < 4095)) := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [chkTrans, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨a, b⟩, c⟩ := h
    by_cases hs : s = lo
    · subst hs
      refine ⟨?_, ?_⟩
      · rcases a with a | ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
        · exact Or.inl (Nat.eq_of_beq_eq_true a)
        · exact Or.inr ⟨Nat.le_of_ble_eq_true a1, Nat.eq_of_beq_eq_true a2, by simpa [Nat.blt_eq] using a3, by simpa [Nat.blt_eq] using a4⟩
      · rcases b with b | ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩
        · exact Or.inl (Nat.eq_of_beq_eq_true b)
        · exact Or.inr ⟨Nat.eq_of_beq_eq_true a1, Nat.eq_of_beq_eq_true a2, by simpa [Nat.blt_eq] using a3, by simpa [Nat.blt_eq] using a4⟩
    · exact ih c (by omega) (by omega)

/-- every stored unit writes a machine column that gets a new value -/
def chkOuts (T : Tabs) (l : ℕ) : List Raw → Bool
  | [] => true
  | r :: rs => Nat.ble 62 r.out && Nat.blt r.out 1408 && Nat.beq (T.level (T.own (l + 1) r.out)) (l + 1) && chkOuts T l rs

theorem chkOuts_sound {T : Tabs} {l : ℕ} {rs : List Raw} (h : chkOuts T l rs = true) :
    ∀ r ∈ rs, 62 ≤ r.out ∧ r.out < 1408 ∧ T.level (T.own (l + 1) r.out) = l + 1 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [chkOuts, Bool.and_eq_true] at h
    obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨Nat.le_of_ble_eq_true a, by simpa [Nat.blt_eq] using b, Nat.eq_of_beq_eq_true c⟩
    · exact ih d q hq

theorem rawMlp_zero (rs : List Raw) (x : Col) (s : ℕ) (h : ∀ r ∈ rs, r.out ≠ s) : rawMlp rs x s = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold rawMlp
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    cases hb : Nat.beq r.out s
    · simp
    · exact absurd (Nat.eq_of_beq_eq_true hb) (h r List.mem_cons_self)

/-! ### runs -/

/-- one position's residual streams `x l` before the parts `st … en` of the machine's layers.  `stored l` are the stored units of the
feed-forward parts (even `l`); an attention part (odd `l`) may add anything to the columns that get a new value there. -/
structure Run (T : Tabs) (stored : ℕ → List Raw) (x : ℕ → Col) (st en : ℕ) : Prop where
  cst : ∀ s, s < 62 → x st s = 2 ^ 40
  empty : ∀ s, 62 ≤ s → T.own st s = 4095 → x st s = 0
  ff : ∀ l, st ≤ l → l < en → l % 2 = 0 → ∀ s, x (l + 1) s = x l s + rawMlp (stored l) (x l) s
  attn : ∀ l, st ≤ l → l < en → l % 2 = 1 → ∀ s, (s < 62 ∨ T.own (l + 1) s = T.own l s) → x (l + 1) s = x l s

/-- the finite checks for the parts `st … en - 1` -/
structure TabsOk (T : Tabs) (stored : ℕ → List Raw) (st en : ℕ) : Prop where
  trans : ∀ l, st ≤ l → l < en → chkTrans T l 62 1346 = true
  outs : ∀ l, st ≤ l → l < en → l % 2 = 0 → chkOuts T l (stored l) = true
  far : ∀ l s, 1408 ≤ s → T.own l s = 4095
  lev : T.level 4095 = 0

/-- the number that each value has in a run -/
noncomputable def sig (T : Tabs) (x : ℕ → Col) (st : ℕ) : Val := fun d =>
  if d = 0 then 1 else if d = 4095 then 0 else x (max (T.level d) st) (T.slot d)

theorem run_holds {T : Tabs} {stored : ℕ → List Raw} {x : ℕ → Col} {st en : ℕ} (R : Run T stored x st en) (K : TabsOk T stored st en)
    (hlt : st < en) (l : ℕ) (h1 : st ≤ l) (h2 : l ≤ en) : Holds (T.own l) (x l) (sig T x st) := by
  have one : sig T x st 0 = 1 := by simp [sig]
  have zer : sig T x st 4095 = 0 := by simp [sig]
  induction l, h1 using Nat.le_induction with
  | base =>
    refine ⟨one, R.cst, fun s hs => ?_⟩
    by_cases hf : 1408 ≤ s
    · rw [K.far _ _ hf, zer]; exact R.empty s hs (K.far _ _ hf)
    · rcases (chkTrans_sound (K.trans st le_rfl hlt) s hs (by omega)).1 with h | ⟨a, b, c, d⟩
      · rw [h, zer]; exact R.empty s hs h
      · unfold sig
        rw [ite_eq_right (by omega), ite_eq_right (by omega), b, max_eq_right a]
  | succ l h1 ih =>
    have H := ih (by omega)
    have hl : l < en := by omega
    -- a column that keeps its value is not written
    have keep : ∀ s, (s < 62 ∨ T.own (l + 1) s = T.own l s) → x (l + 1) s = x l s := by
      intro s hs
      rcases Nat.mod_two_eq_zero_or_one l with e | e
      · rw [R.ff l h1 hl e s, rawMlp_zero, add_zero]
        intro r hr he
        obtain ⟨a, b, c⟩ := chkOuts_sound (K.outs l h1 hl e) r hr
        rw [he] at a b c
        rcases hs with hs | hs
        · omega
        · rw [hs] at c
          rcases (chkTrans_sound (K.trans l h1 hl) s a (by omega)).1 with h | ⟨p, _⟩
          · rw [h, K.lev] at c; omega
          · omega
      · exact R.attn l h1 hl e s hs
    refine ⟨one, fun s hs => by rw [keep s (Or.inl hs)]; exact H.cst s hs, fun s hs => ?_⟩
    by_cases hf : 1408 ≤ s
    · have e1 := K.far (l + 1) s hf
      have e2 := K.far l s hf
      rw [keep s (Or.inr (by rw [e1, e2])), H.col s hs, e1, e2]
    · rcases (chkTrans_sound (K.trans l h1 hl) s hs (by omega)).2 with h | ⟨a, b, c, d⟩
      · rw [keep s (Or.inr h), H.col s hs, h]
      · unfold sig
        rw [ite_eq_right (by omega), ite_eq_right (by omega), a, b, max_eq_left (by omega)]

/-- in a run, every value that a feed-forward part defines is what its units compute -/
theorem run_eqns {T : Tabs} {stored : ℕ → List Raw} {x : ℕ → Col} {st en : ℕ} (R : Run T stored x st en) (K : TabsOk T stored st en)
    (hlt : st < en) (l : ℕ) (h1 : st ≤ l) (h2 : l < en) (e : l % 2 = 0) (p : ℕ) (ns : List Node)
    (hc : chkNodes (T.own l) T.slot T.old ns (stored l) = true) (hi : chkIds T l p ns = true) : Eqns (sig T x st) ns := by
  have H := run_holds R K hlt l h1 (by omega)
  obtain ⟨g1, g2⟩ := chkNodes_sound H ns (stored l) hc
  intro n hn
  obtain ⟨a1, a2, a3, a4, a5⟩ := chkIds_sound hi n hn
  obtain ⟨b1, b2⟩ := g2 n hn
  have zer : sig T x st 4095 = 0 := by simp [sig]
  have e1 : sig T x st n.d = x (l + 1) (T.slot n.d) := by
    unfold sig
    rw [ite_eq_right (by omega), ite_eq_right (by omega), a3, max_eq_left (by omega)]
  unfold Eqn
  rw [e1, R.ff l h1 h2 e, g1, deltas_one hi _ n hn, H.col _ b1, b2, a5]
  unfold delta
  by_cases ho : T.old n.d = 0
  · rw [ite_eq_left ho, ite_eq_left ho, zer]; ring
  · rw [ite_eq_right ho, ite_eq_right ho]; ring

end Chip
