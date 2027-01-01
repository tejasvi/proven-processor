/-
Chip.ChatValues: two positions whose tables hold the same have the same values, except for those of `apart` (Chip.ChatSame).
-/
import Chip.ChatSameA
import Chip.ChatSameB

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- What the numbers of one position satisfy, whatever its token is: the constant is 1, every unit gives its value, and the heads read the tables as they stand behind the position. -/
structure Reading (σ : Vals) (S : States) (n : ℕ) : Prop where
  one : σ n 0 = 1
  ff : ∀ l, Eqns (σ n) (nodesOf l)
  made : ∀ l v, madeBy l v → σ n v = partOut σ n (headsOf l) (fun j x => S l j x n) v
  rom : ∀ b, b < 4 → σ n (562 + b) = σ n (2918 + b) + partOut σ n (headsOf 7) (fun j x => S 7 j x n) (562 + b)
  ram : ∀ i, i < 32 → σ n (2689 + i) = σ n (2922 + i) + partOut σ n (headsOf 15) (fun j x => S 15 j x n) (2689 + i)

theorem Trace.here {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n) : Reading σ S n := ⟨T.one hn, T.ff n hn, T.made n hn, T.rom n hn, T.ram n hn⟩

/-! ### the same read at two positions -/

section
variable {σ τ : Vals} {n m : ℕ}

theorem rowsOn_two {cs : List Ch} (h : ∀ c ∈ cs, chv σ n c = chv τ m c) : rowsOn σ n cs = rowsOn τ m cs := by
  unfold rowsOn
  rw [List.filter_congr fun c hc => by rw [h c hc]]

theorem vhOut_two {qs : List Ch} {h : VH} (hq : ∀ c ∈ qs, chv σ n c = chv τ m c) (hz : ∀ p ∈ h.z, ev (σ n) p.2 = ev (τ m) p.2) (S : St) (v : ℕ) : vhOut σ n qs h S v = vhOut τ m qs h S v := by
  unfold vhOut
  congr 1
  refine List.map_congr_left fun o _ => ?_
  have : ev (σ n) ((h.z.find? fun z => Nat.beq z.1 o.1).getD (0, [])).2 = ev (τ m) ((h.z.find? fun z => Nat.beq z.1 o.1).getD (0, [])).2 := by
    cases e : h.z.find? fun z => Nat.beq z.1 o.1 with
    | none => rfl
    | some z => exact hz z (List.mem_of_find?_eq_some e)
  rw [this, rowsOn_two hq]

theorem partOut_two {hs : List HD} (h : ∀ g ∈ hs, (∀ c ∈ g.q, chv σ n c = chv τ m c) ∧ ∀ v ∈ g.vh, ∀ p ∈ v.z, ev (σ n) p.2 = ev (τ m) p.2) {S T : ℕ → ℕ → St}
    (hS : ∀ j g, hs[j]? = some g → ∀ x w, g.vh[x]? = some w → S j x = T j x) (v : ℕ) : partOut σ n hs S v = partOut τ m hs T v := by
  unfold partOut hdOut
  congr 1
  refine numbered_two hs 0 fun j g hg => ?_
  rw [Nat.zero_add]
  congr 1
  refine numbered_two g.vh 0 fun x w hw => ?_
  rw [Nat.zero_add, hS j g hg x w hw]; exact vhOut_two (h g (List.mem_of_getElem? hg)).1 ((h g (List.mem_of_getElem? hg)).2 w (List.mem_of_getElem? hw)) _ _
where
  numbered_two {α β : Type} {f g : ℕ → α → β} (l : List α) (k : ℕ) (h : ∀ i a, l[i]? = some a → f (k + i) a = g (k + i) a) : numbered f k l = numbered g k l := by
    induction l generalizing k with
    | nil => rfl
    | cons a l ih =>
      rw [numbered_cons, numbered_cons, show f k a = g k a from h 0 a rfl, ih (k + 1) fun i b hb => by rw [show k + 1 + i = k + (i + 1) by omega]; exact h (i + 1) b (by simpa using hb)]

end

theorem chv_nowC {σ : Vals} {n : ℕ} {c : Ch} (h : nowC c = true) : chv σ n c = ev (σ n) c.f := by
  unfold nowC at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold chv tapAt
  rw [h.1.1.1, h.1.1.2, h.1.2, h.2]; simp

theorem mask_mem (ds : List Node) (v : ℕ) : ∀ a : ℕ, Nat.testBit (ds.foldl (fun a n => a ||| 1 <<< n.d) a) v = true → Nat.testBit a v = true ∨ ∃ d ∈ ds, d.d = v := by
  induction ds with
  | nil => intro a h; exact Or.inl h
  | cons d ds ih =>
    intro a h
    rcases ih _ h with h | ⟨e, he, h⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        exact Or.inr ⟨d, List.mem_cons_self, by omega⟩
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h⟩

/-! ### the same values -/

section
variable {σ τ : Val} {l : ℕ} (K : ∀ v, v < 2954 → apart v = false → T0.level v ≤ l → σ v = τ v)
include K

theorem ev_known {f : Form} (h : knownF l f = true) : ev σ f = ev τ f := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    obtain ⟨d, c⟩ := p
    unfold knownF at h ih
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.ble_eq] at h1
    rw [ev_cons, ev_cons, ih h2, K d h1.1.2 h1.1.1 h1.2]

theorem evS_known {us : List U} (h : (us.all fun u => knownF l u.a && knownF l u.b) = true) : evS σ us = evS τ us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [evS_cons, evS_cons, ih h.2]
    unfold evU
    rw [ev_known K h.1.1, ev_known K h.1.2]

end

/-- **Same tables, same values.**  At two positions let the tables of the parts 5 to 19 hold the same, let the shared marks of the tokens agree, the program counter with the number of instructions since the last jump, and the marks of
the two counters of a record.  Then all values agree, except for those that `apart` names. -/
theorem same_values {σ τ : Vals} {S T : States} {n m : ℕ} (A : Reading σ S n) (B : Reading τ T m) (tok : ∀ v, v < 286 → apart v = false → σ n v = τ m v) (first : ∀ v, 286 ≤ v → v < 303 → σ n v = τ m v)
    (marks : ∀ v, placeMark v = true → σ n v = τ m v) (tables : ∀ l, 5 ≤ l → ∀ j h, (headsOf l)[j]? = some h → ∀ x w, h.vh[x]? = some w → S l j x n = T l j x m) : ∀ v, v < 2954 → apart v = false → σ n v = τ m v := by
  have claim : ∀ L v, v < 2954 → apart v = false → T0.level v ≤ L → σ n v = τ m v := by
    intro L
    induction L with
    | zero =>
      intro v hv ha hL
      have s := List.all_eq_true.mp source_level v (List.mem_range.mpr hv)
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at s
      unfold sourceOk at s
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, ha] at s
      by_cases p : placeMark v = true
      · exact marks v p
      · refine tok v ?_ ha
        rcases s with s | s
        · simp only [Bool.eq_false_iff.mpr p, Bool.false_eq_true, false_or] at s; omega
        · omega
    | succ L ih =>
      intro v hv ha hL
      by_cases hle : T0.level v ≤ L
      · exact ih v hv ha hle
      have e : T0.level v = L + 1 := by omega
      by_cases p : placeMark v = true
      · exact marks v p
      -- an attention part
      have att : ∀ l, L = l → 5 ≤ l → (headsOf l).all (knownH l) = true → ∀ v, partOut σ n (headsOf l) (fun j x => S l j x n) v = partOut τ m (headsOf l) (fun j x => T l j x m) v := by
        intro l hl h5 hk v
        subst hl
        refine partOut_two (fun g hg => ?_) (tables L h5) v
        have := List.all_eq_true.mp hk g hg
        unfold knownH at this
        simp only [Bool.and_eq_true, List.all_eq_true] at this
        exact ⟨fun c hc => by rw [chv_nowC (this.1 c hc).1, chv_nowC (this.1 c hc).1]; exact ev_known ih (this.1 c hc).2, fun w hw q hq => ev_known ih (this.2 w hw q hq)⟩
      -- a feed-forward part
      have ffn : ∀ l ds, L = l → nodesOf l = ds → ds.all (knownN l) = true → sourceIn l ds = true → sourceOk v = false → σ n v = τ m v := by
        intro l ds hl hd hk hs hso
        subst hl
        have b := List.all_eq_true.mp hs v (List.mem_range.mpr hv)
        rw [hso, e] at b
        simp only [Bool.false_or, Nat.beq_refl, Bool.not_true] at b
        rcases mask_mem ds v 0 b with h0 | ⟨d, hm, rfl⟩
        · simp at h0
        · have k := List.all_eq_true.mp hk d hm
          unfold knownN at k
          rw [ha, Bool.eq_false_iff.mpr p, Bool.false_or, Bool.false_or] at k
          have e1 := A.ff L d (by rw [hd]; exact hm)
          have e2 := B.ff L d (by rw [hd]; exact hm)
          unfold Eqn at e1 e2
          rw [e1, e2, evS_known ih k]
      have s := List.all_eq_true.mp source_level v (List.mem_range.mpr hv)
      rw [Bool.or_eq_true] at s
      by_cases so : sourceOk v = true
      · have so' := so
        unfold sourceOk at so'
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, ha, p, Bool.false_eq_true, false_or] at so'
        rw [e] at so'
        rcases so' with ((((((((so' | so') | so') | so') | so') | so') | so') | so') | so') | so'
        · exact tok v so'.2 ha
        · exact first v so'.1.2 so'.2
        · have h : madeBy 5 v := ⟨so'.1.2, so'.2⟩
          rw [A.made 5 v h, B.made 5 v h]; exact att 5 (by omega) le_rfl knownH5 v
        · obtain ⟨b, hb, rfl⟩ : ∃ b, b < 4 ∧ v = 562 + b := ⟨v - 562, by omega, by omega⟩
          have l6 : T0.level (2918 + b) ≤ L ∧ apart (2918 + b) = false := by
            have : ∀ b, b < 4 → T0.level (2918 + b) ≤ 7 ∧ apart (2918 + b) = false := by decide +kernel
            exact ⟨(this b hb).1.trans (by omega), (this b hb).2⟩
          rw [A.rom b hb, B.rom b hb, ih (2918 + b) (by omega) l6.2 l6.1, att 7 (by omega) (by norm_num) knownH7]
        · have h : madeBy 9 v := ⟨so'.1.2, so'.2⟩
          rw [A.made 9 v h, B.made 9 v h]; exact att 9 (by omega) (by norm_num) knownH9 v
        · have h : madeBy 11 v := ⟨so'.1.2, so'.2⟩
          rw [A.made 11 v h, B.made 11 v h]; exact att 11 (by omega) (by norm_num) knownH11 v
        · have h : madeBy 13 v := ⟨so'.1.2, so'.2⟩
          rw [A.made 13 v h, B.made 13 v h]; exact att 13 (by omega) (by norm_num) knownH13 v
        · obtain ⟨b, hb, rfl⟩ : ∃ b, b < 32 ∧ v = 2689 + b := ⟨v - 2689, by omega, by omega⟩
          have l6 : T0.level (2922 + b) ≤ L ∧ apart (2922 + b) = false := by
            have : ∀ b, b < 32 → T0.level (2922 + b) ≤ 15 ∧ apart (2922 + b) = false := by decide +kernel
            exact ⟨(this b hb).1.trans (by omega), (this b hb).2⟩
          rw [A.ram b hb, B.ram b hb, ih (2922 + b) (by omega) l6.2 l6.1, att 15 (by omega) (by norm_num) knownH15]
        · have h : madeBy 17 v := ⟨so'.1.2, so'.2⟩
          rw [A.made 17 v h, B.made 17 v h]; exact att 17 (by omega) (by norm_num) knownH17 v
        · have h : madeBy 19 v := ⟨so'.1.2, so'.2⟩
          rw [A.made 19 v h, B.made 19 v h]; exact att 19 (by omega) (by norm_num) knownH19 v
      · have s := s.resolve_left so
        have so := Bool.eq_false_iff.mpr so
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq, e] at s
        rcases s with s | s | s | s | s | s | s | s | s
        · exact ffn 2 _ (by omega) rfl known2 source2 so
        · exact ffn 4 _ (by omega) rfl known4 source4 so
        · exact ffn 8 _ (by omega) rfl known8 source8 so
        · exact ffn 10 _ (by omega) rfl known10 source10 so
        · exact ffn 12 _ (by omega) rfl known12 source12 so
        · exact ffn 14 _ (by omega) rfl known14 source14 so
        · exact ffn 16 _ (by omega) rfl known16 source16 so
        · exact ffn 18 _ (by omega) rfl known18 source18 so
        · exact ffn 20 _ (by omega) rfl known20 source20 so
  exact fun v hv ha => claim (T0.level v) v hv ha le_rfl

end Chip
