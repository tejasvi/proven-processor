/-
Chip.ChatPlace: what stands at a position of a chat, as the proof with rounding needs it, whatever the token there is; and the same seen from a later beginning of the count.
-/
import Chip.ChatEnd

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- **What stands at position `n` of a chat.**  The heads are sharp.  The code of a token is told; or, at a token of the text only, the code columns are empty.  And either the position stands inside a record of the machine; or the machine rests there, at a token of the
text, at a token that prints a character, or at the end mark of a run. -/
structure Standing (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (S : States) (n : ℕ) : Prop where
  sharp : HeadsSharp (sigN x) S n
  told : (ids n < 248320 ∧ ∀ i, i < 21 → evS (sigN x n) (exitU i) = 0) ∨ ∃ t : Tok, t.fam < 21 ∧ t.pay < 65536 ∧ Tells (sigN x n) t
  kind : (Site (sigN x n) ∧ ∃ t, Known t ∧ ids n = idOf t) ∨
    ((∃ (E : M.Env) (s : M.State) (far : Bool), Resting E s (sigN x) S n far ∧ M.opOf (E.rom s.pc) ∈ runOps) ∧ Flags (sigN x n) ∧
      (ids n < 248320 ∨ ∃ t : Tok, (t.fam = M.fBYTE ∨ t.fam = M.fHALT) ∧ Known t ∧ ids n = idOf t))

/-! ### another beginning of the count -/

section
variable {σ : Vals} {S : States} {d m : ℕ} (hm : 3 ≤ m)
include hm

theorem chv_shift (c : Ch) : chv (fun n => σ (n + d)) m c = chv σ (m + d) c := by
  unfold chv
  beta_reduce
  rw [show m - 1 + d = m + d - 1 by omega, show m - 2 + d = m + d - 2 by omega, show m - 3 + d = m + d - 3 by omega]

theorem HeadsSharp.shift (H : HeadsSharp (fun n => σ (n + d)) (fun l j w n => S l j w (n + d)) m) : HeadsSharp σ S (m + d) where
  crisp l g hg := crisp_same (n := m) (m := m + d) rfl (fun c _ => chv_shift hm c) (lagH_part l g hg) (H.crisp l g hg)
  pieces last hl k hk i hi := by have := H.pieces last hl k hk i hi; rwa [show m - k + d = m + d - k by omega] at this
  counter l j g hc hg := by
    obtain ⟨reset, stp, dest, e, h, r⟩ := H.counter l j g hc hg
    refine ⟨reset, stp, dest, e, h, r.trans ?_⟩
    exact vhOut_two (σ := fun n => σ (n + d)) (τ := σ) (n := m) (m := m + d) (fun c _ => chv_shift hm c) (fun _ _ => rfl) _ _
  pairs l hl g hg := by
    have q : rowsOn (fun n => σ (n + d)) m g.q = rowsOn σ (m + d) g.q := rowsOn_two fun c _ => chv_shift hm c
    rw [← q]; exact H.pairs l hl g hg
  clear := H.clear
  four := H.four
  seld := H.seld

end

theorem Resting.shift {E : M.Env} {s : M.State} {σ : Vals} {S : States} {p m : ℕ} {far : Bool} (p2 : 2 ≤ p) (m2 : 2 ≤ m) (I : Resting E s (fun n => σ (n + (p - 2))) (shiftS p S) m far) (R : Reading σ S (m + (p - 2))) :
    Resting E s σ S (m + (p - 2)) far where
  here := R
  loaded := by have := I.loaded; rwa [shiftS_shiftS m2 p2, show m + p - 2 = m + (p - 2) by omega] at this
  anchor := I.anchor
  count := I.count
  quiet := I.quiet
  bits := I.bits
  pc := I.pc
  cnt := I.cnt
  place := I.place
  place' := I.place'

/-! ### the next record -/

/-- the operations of the base set other than an environment call always make a step -/
theorem step_defined {E : M.Env} {s : M.State} (hn : s.n ≠ 63) (hop : M.opOf (E.rom s.pc) ∈ baseOps) (ne : M.opOf (E.rom s.pc) ≠ M.oECALL) : ∃ r, M.step E s = some r := by
  unfold M.step
  rw [ite_eq_right hn]
  dsimp only
  generalize M.opOf (E.rom s.pc) = u at hop ne
  simp only [baseOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl ne | exact ⟨_, rfl⟩

/-- where the machine's step is left open, the instruction prints a character -/
theorem prints_of_none {E : M.Env} {s : M.State} (hop : M.opOf (E.rom s.pc) ∈ runOps) (h : M.stepM E s = none) : ∃ q, Prints E s q := by
  have hn : s.n ≠ 63 := fun e => by unfold M.stepM M.step at h; rw [ite_eq_left e, ite_eq_left e] at h; simp at h
  have hb : M.step E s = none := by
    cases hs : M.step E s with
    | none => rfl
    | some r => rw [M.stepM_step hs] at h; simp at h
  have h1 : M.opOf (E.rom s.pc) ∈ baseOps := by
    rcases List.mem_append.mp hop with h1 | h1
    · exact h1
    · exfalso
      have : ∀ u ∈ mOps, u ∈ M.mulOps ∨ u ∈ M.divOps := by decide
      unfold M.stepM at h; rw [ite_eq_right hn] at h; dsimp only at h
      cases hm : M.mulAlu (M.opOf (E.rom s.pc)) (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc))) with
      | some v => rw [hm] at h; simp at h
      | none =>
        rw [hm] at h
        rcases this _ h1 with m | d
        · obtain ⟨v, hv⟩ := (M.mulAlu_isSome _ (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc)))).mpr m
          rw [hv] at hm; simp at hm
        · obtain ⟨v, hv⟩ := (M.divAlu_isSome _ (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc)))).mpr d
          rw [hv] at h; simp at h
  have h2 : M.opOf (E.rom s.pc) = M.oECALL := by
    by_contra hc
    obtain ⟨r, hr⟩ := step_defined hn h1 hc
    rw [hr] at hb; simp at hb
  have h3 : s.get (M.rs1Of (E.rom s.pc)) = 1 := by
    by_contra hc
    unfold M.step at hb
    rw [ite_eq_right hn] at hb
    dsimp only at hb
    rw [h2] at hb
    have hb : M.call s (s.get (M.rs1Of (E.rom s.pc))) = none := hb
    unfold M.call at hb
    rw [ite_eq_right hc] at hb
    split_ifs at hb
  exact ⟨_, hn, h2, h3, rfl⟩

theorem stepM_toks_pos {E : M.Env} {s : M.State} {r : M.Step} (hr : M.stepM E s = some r) : 1 ≤ r.toks.length := by
  rcases M.stepM_cases hr with hb | ⟨_, _, v, _, rfl⟩ | ⟨_, _, rfl⟩
  · have K := M.step_rec hb
    cases K <;> simp [M.faultRec]
    exact (valRec_len _).1
  · unfold M.finish; split_ifs <;> simp
    exact (valRec_len _).1
  · unfold M.finishDiv; split_ifs <;> simp [M.digitRec]

/-! ### the kinds of positions -/

/-- from any instruction on there is a next record, and every endless run says it -/
theorem must_on {E : M.Env} {s0 : M.State} (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s) (hop : M.opOf (E.rom s.pc) ∈ runOps) : ∃ w, l.length < w.length ∧ MustSay E s0 w := by
  cases hr : M.stepM E s with
  | some r => exact ⟨l ++ r.toks, by have := stepM_toks_pos hr; rw [List.length_append]; omega, mustSay_next ha hn h hop hr⟩
  | none =>
    obtain ⟨q, pr⟩ := prints_of_none hop hr
    exact ⟨l ++ [⟨M.fBYTE, q⟩], by rw [List.length_append, List.length_singleton]; omega, mustSay_print ha hn h pr⟩

section
variable {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S) {E : M.Env} {s1 : M.State} {p : ℕ} (p2 : 2 ≤ p) (L : Loaded E s1 (shiftS p S)) (B : Begins (fun n => ids (n + (p - 2))) (shiftS p S)) {w : List Tok}
  (hw : MustSay E s1 w) {m : ℕ} (h3 : 3 ≤ m) (hN : m + (p - 2) ≤ N) (hl : m < 3 + w.length)
include R p2 L B hw h3 hN hl

/-- the next token of the machine is told at every token of a stretch, also at the character where it begins -/
theorem told_at : ∃ t, Known t ∧ Tells (sigN x (m + (p - 2))) t := (stretch_told (R.from p2) L B hw h3 (by omega) hl).1

/-- a token inside a record -/
theorem record_place (go : m = 3 → ids (p + 1) = idOf ⟨M.fGO, 0⟩) : Standing ids x S (m + (p - 2)) := by
  have g : m = 3 → ids (3 + (p - 2)) = idOf ⟨M.fGO, 0⟩ := fun h => by rw [show 3 + (p - 2) = p + 1 by omega]; exact go h
  obtain ⟨t, k, tl⟩ := told_at R p2 L B hw h3 hN hl
  obtain ⟨st, sh⟩ := stretch_inside (R.from p2) L B hw h3 (by omega) hl g
  have sh : HeadsSharp (sigN x) S (m + (p - 2)) := HeadsSharp.shift h3 (by rw [shiftS_eq p2] at sh; exact sh)
  refine ⟨sh, Or.inr ⟨t, lt_trans k.1 (by norm_num), known_pay k, tl⟩, Or.inl ⟨st, ?_⟩⟩
  by_cases h : m = 3
  · exact ⟨⟨M.fGO, 0⟩, by decide, by rw [h]; exact g h⟩
  · exact (stretch_forced (R.from p2) L B (fun tok σ S' T L' G => (hw tok σ S' T L' G).1) m h3 (by omega) (by omega)).1 m (by omega) le_rfl

end

/-- the last token of a stretch -/
theorem Leaves.place {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S) {E : M.Env} {s : M.State} {p m : ℕ} {b : Bool} (p2 : 2 ≤ p) (m3 : 3 ≤ m)
    (Lv : Leaves E s (fun n => x (n + (p - 2))) (shiftS p S) m b) (hop : M.opOf (E.rom s.pc) ∈ runOps) {t : Tok} (ht : t.fam = M.fBYTE ∨ t.fam = M.fHALT) (k : Known t) (is : ids (m + (p - 2)) = idOf t) {q : ℕ} (hq : q < 65536)
    (tl : Tells (sigN x (m + (p - 2))) ⟨20, q⟩) : Standing ids x S (m + (p - 2)) where
  sharp := HeadsSharp.shift m3 (by have := Lv.sharp; rw [shiftS_eq p2] at this; exact this)
  told := Or.inr ⟨⟨20, q⟩, by norm_num, hq, tl⟩
  kind := Or.inr ⟨⟨E, s, false, Resting.shift p2 (by omega) Lv.rests (R.reading (by omega)), hop⟩, Lv.flags, Or.inr ⟨t, ht, k, is⟩⟩

end Chip
