/-
Chip.ChatEnd: the last token of a stretch of a run inside the chat program: the token that prints a character, or the end mark.  Behind it the machine rests at the next instruction, and the circuit tells the code of the character,
or of a new line.
-/
import Chip.ChatSharp

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### in the named circuit -/

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {N : ℕ} (G : Greedy tok σ N) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s)
include T L G ha hn h

/-- the record of an instruction that prints a character is one token -/
theorem print_next {q : ℕ} (pr : Prints E s q) (hN : 3 + l.length < N) : ∀ i t, (l ++ [⟨M.fBYTE, q⟩])[i]? = some t → tok (4 + i) = t := by
  obtain ⟨K, I⟩ := run_right T L G ha hn h (by omega)
  intro i t ht
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi] at ht; exact K i t ht
  · have hi' : i = l.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)] at ht; simp at ht
    subst hi'
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at ht
    obtain rfl : (⟨M.fBYTE, q⟩ : Tok) = t := by simpa using ht
    have P := I.posIn T L pr.ops
    have := G (3 + l.length) (by omega) (by omega) ⟨M.fBYTE, q⟩ ⟨show M.fBYTE < 20 by decide, pr.lt⟩ (P.say_print pr)
    rwa [show 3 + l.length + 1 = 4 + l.length by omega] at this

/-- every position up to the one where an instruction of the base set begins stands inside a record -/
theorem inside_upto (hop : M.opOf (E.rom s.pc) ∈ baseOps) (hN : 3 + l.length ≤ N) (m : ℕ) (m1 : 3 ≤ m) (m2 : m ≤ 3 + l.length) : Inside E tok σ S m := by
  by_cases hlt : m < 3 + l.length
  · exact inside_run T L G ha hn h hN m m1 hlt
  · obtain rfl : m = 3 + l.length := by omega
    exact Or.inl ⟨s, 0, (run_right T L G ha hn h hN).2, hop, by norm_num⟩

/-- … and there the tables of bits are clean -/
theorem clean_upto (hop : M.opOf (E.rom s.pc) ∈ baseOps) (hN : 3 + l.length ≤ N) (n : ℕ) (h2 : 2 ≤ n) (h3 : n ≤ 3 + l.length) : ∀ l j x, BitTable l j x → Clean (S l j x n) :=
  clean_run T L.clean n h2 fun m m1 m2 => by
    have i := inside_upto T L G ha hn h hop hN m m1 (by omega)
    exact ⟨i.site T L L.cap, i.fam11⟩

/-- the position before the end mark of a run -/
theorem before_end (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (hN : 3 + (l ++ r.toks).length ≤ N) (stop : r.next = none) :
    ∃ m j, 3 + (l ++ r.toks).length = m + 1 ∧ Inv E tok σ S m s j ∧ (tok (m + 1)).fam = M.fHALT ∧ s.n < 63 ∧ ∀ l j x, BitTable l j x → Clean (S l j x m) := by
  obtain ⟨K, I⟩ := run_right T L G ha hn h (by rw [List.length_append] at hN; omega)
  have h63 : s.n ≠ 63 := by
    intro e
    unfold M.stepM M.step at hr
    rw [ite_eq_left e, ite_eq_left e] at hr
    simp only [Option.some.injEq] at hr
    rw [← hr] at stop; simp at stop
  have lt : s.n < 63 := by have := I.count; omega
  have hb : M.step E s = some r := by
    rcases M.stepM_cases hr with hb | ⟨_, _, v, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hb
    · rw [finish_next] at stop; simp at stop
    · rw [finishDiv_next] at stop; simp at stop
  have hop' : M.opOf (E.rom s.pc) ∈ baseOps := by
    rcases List.mem_append.mp hop with h1 | h1
    · exact h1
    · have : ∀ u ∈ mOps, u ∈ M.mulOps ∨ u ∈ M.divOps := by decide
      rw [M.step_none h63 (this _ h1)] at hb; simp at hb
  obtain ⟨c, rfl⟩ | rfl : (∃ c, r = ⟨M.faultRec c s.pc, none⟩) ∨ r = ⟨[⟨M.fHALT, 0⟩], none⟩ := by
    have K := M.step_rec hb
    cases K with
    | fault c _ => exact Or.inl ⟨c, rfl⟩
    | halt _ _ => exact Or.inr rfl
    | _ => simp at stop
  swap
  · -- the end mark alone
    simp only [List.length_append, List.length_singleton] at hN ⊢
    have last := (I.record T L G hop' hb (by simp only [List.length_singleton]; omega)).1 0 ⟨M.fHALT, 0⟩ rfl
    exact ⟨3 + l.length, 0, by omega, I, by rw [show 3 + l.length + 1 = 3 + l.length + 1 + 0 by omega, last], lt, clean_there T L G ha hn h hop hr (by simp only [List.length_append, List.length_singleton]; omega) (3 + l.length) (by omega)
      (by simp only [List.length_append, List.length_singleton]; omega)⟩
  have flen : (M.faultRec c s.pc).length = 10 := by simp [M.faultRec]
  rw [List.length_append, flen] at hN ⊢
  have fam : ∀ i, i < 9 → ∃ t, (M.faultRec c s.pc)[i]? = some t ∧ t.fam ∈ [M.fV, M.fFLT, M.fHEX] := by
    intro i hi; unfold M.faultRec; interval_cases i <;> exact ⟨_, rfl, by simp⟩
  obtain ⟨J, _⟩ := I.walk T L G hop' hb 9 (by omega) fam
  have last := (I.record T L G hop' hb (by rw [flen]; omega)).1 9 ⟨M.fHALT, 0⟩ (by unfold M.faultRec; rfl)
  exact ⟨3 + l.length + 9, 9, by omega, J, by rw [show 3 + l.length + 9 + 1 = 3 + l.length + 1 + 9 by omega, last], lt,
    clean_there T L G ha hn h hop hr (by rw [List.length_append, flen]; omega) (3 + l.length + 9) (by omega) (by rw [List.length_append, flen]; omega)⟩

end

/-- what every endless run says when the next instruction prints a character -/
theorem mustSay_print {E : M.Env} {s0 : M.State} (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s) {q : ℕ} (pr : Prints E s q) : MustSay E s0 (l ++ [⟨M.fBYTE, q⟩]) := by
  intro tok σ S T L G
  refine ⟨print_next T L (G (4 + l.length)) ha hn h pr (by omega), fun n h1 h2 => ?_⟩
  have i := inside_upto T L (G (3 + l.length)) ha hn h pr.ops le_rfl n h1 (by rw [List.length_append, List.length_singleton] at h2; omega)
  exact ⟨i.site T L L.cap, i.fam11⟩

/-! ### in the network -/

/-- At position `m` the machine rests at the next instruction, and the heads are as the rounding proof asks; the run flag is on (`b`) or off; the two counters of a record were just reset; and the flag of a tool call is the one before the
stretch. -/
structure Leaves (E : M.Env) (s : M.State) (x : ℕ → ℕ → Col) (S : States) (m : ℕ) (b : Bool) : Prop where
  rests : Resting E s (sigN x) S m false
  sharp : HeadsSharp (sigN x) S m
  flags : Flags (sigN x m)
  run : ∀ c, S 1 4 0 m 0 c = bitRow 1 (if b then 1 else 0) c
  fresh : S 1 2 0 m = justReset ∧ S 1 3 0 m = justReset
  flag : ∀ c, S 1 5 0 m 0 c = S 1 5 0 2 0 c

section
variable {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
include R L

omit L in
/-- what holds in the endless run of the named circuit holds in the network -/
theorem Continued.leaves {p : ℕ} {d : Tok} {tok : ℕ → Tok} {σ : Vals} {T : States} (C : Continued ids x S E s0 p d tok σ T) (h4 : 4 ≤ p) {s : M.State} {b : Bool} (I : Resting E s σ T p false)
    (hop : M.opOf (E.rom s.pc) ∈ runOps) (hf : (tok p).fam = M.fBYTE ∨ (tok p).fam = M.fHALT) (rn : ev (σ p) running = B ((tok p).fam = M.fBYTE))
    (run : ∀ c, T 1 4 0 p 0 c = bitRow 1 (if b then 1 else 0) c) (f2 : T 1 2 0 p = justReset) (f3 : T 1 3 0 p = justReset) : Leaves E s x S p b := by
  have v := C.vals p le_rfl (by omega)
  have st := C.states p le_rfl (by omega)
  have ld : Loaded E s (shiftS p S) := I.loaded.congr fun l j w => by rw [shiftS_two, shiftS_two]; exact (st l j w).symm
  have rs : Resting E s (sigN x) S p false :=
    ⟨net_reading R.net R.exist (by omega), ld, I.anchor, I.count, by rw [← v]; exact I.quiet, by rw [← v]; exact I.bits, by rw [← v]; exact I.pc, by rw [← v]; exact I.cnt, by rw [← v]; exact I.place, by rw [← v]; exact I.place'⟩
  have h3 : 3 ≤ p := by omega
  have ct := last_counters C.trace C.loaded h3 I hf
  have sh := C.sharp h3 le_rfl (fun h => absurd h (by omega)) R (last_crisp C.trace C.loaded h3 I hop) ct (I.looks hop).pairs (I.looks hop).seld
  refine ⟨rs, sh, by rw [← v]; exact last_flags C.trace C.loaded h3 ct rn, fun c => by rw [← st]; exact run c, ⟨by rw [← st]; exact f2, by rw [← st]; exact f3⟩, fun c => ?_⟩
  rw [← st, arm_row C.trace p (by omega)]
  exact congrFun (congrFun (C.states 2 (by omega) (by norm_num) 1 5 0) 0) c

variable (B : Begins ids S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s)
include B ha hn h

/-- the tokens of a stretch, with the record of the next instruction -/
theorem stretch_steps (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) {p : ℕ} (h3 : 3 ≤ p) (hp : p ≤ N) (hl : p ≤ 3 + (l ++ r.toks).length) :
    (∀ n, 4 ≤ n → n ≤ p → ∃ t, Known t ∧ ids n = idOf t) ∧ ∀ i t, (l ++ r.toks)[i]? = some t → 4 + i ≤ p → ids (4 + i) = idOf t :=
  stretch_forced R L B (fun _ _ _ T L' G => run_next T L' (G (3 + (l ++ r.toks).length)) ha hn h hop hr (by rw [List.length_append]; omega)) p h3 hp hl

/-- … and when the next instruction prints a character -/
theorem stretch_print {q : ℕ} (pr : Prints E s q) {p : ℕ} (h3 : 3 ≤ p) (hp : p ≤ N) (hl : p ≤ 3 + (l ++ [(⟨M.fBYTE, q⟩ : Tok)]).length) :
    (∀ n, 4 ≤ n → n ≤ p → ∃ t, Known t ∧ ids n = idOf t) ∧ ∀ i t, (l ++ [⟨M.fBYTE, q⟩])[i]? = some t → 4 + i ≤ p → ids (4 + i) = idOf t :=
  stretch_forced R L B (fun _ _ _ T L' G => print_next T L' (G (4 + l.length)) ha hn h pr (by omega)) p h3 hp hl

/-- **Behind the token that prints a character** the machine rests at the next instruction, the run flag is on, and the code of the character is told. -/
theorem stretch_shows {q : ℕ} (pr : Prints E s q) (hop : M.opOf (E.rom s.next.pc) ∈ runOps) (hN : 4 + l.length ≤ N) : Leaves E s.next x S (4 + l.length) true ∧ Tells (sigN x (4 + l.length)) ⟨20, q⟩ := by
  have F := stretch_print R L B ha hn h pr (p := 4 + l.length) (by omega) hN (by rw [List.length_append, List.length_singleton]; omega)
  obtain ⟨tok, σ, T, C⟩ := stretch_endless R L B (p := 4 + l.length) (by omega) hN F.1 ⟨M.fNT, 0⟩ (by decide)
  have G := C.greedy (4 + l.length)
  obtain ⟨_, I⟩ := run_right C.trace C.loaded G ha hn h (by omega)
  have tk : tok (3 + l.length + 1) = ⟨M.fBYTE, q⟩ := by
    have := print_next C.trace C.loaded G ha hn h pr (by omega) l.length ⟨M.fBYTE, q⟩ (by rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)
    rwa [show 4 + l.length = 3 + l.length + 1 by omega] at this
  have lt : s.n < 63 := by have := I.count; have := pr.due; omega
  have cl := clean_upto C.trace C.loaded G ha hn h pr.ops (by omega) (3 + l.length) (by omega) le_rfl
  have f : (tok (3 + l.length + 1)).fam = M.fBYTE := by rw [tk]
  obtain ⟨Rs, rn, row, f2, f3⟩ := I.last C.trace C.loaded (Or.inl f) lt cl
  have say := (I.last_says C.trace C.loaded (Or.inl f) lt cl hop).1 f (by rw [tk]; exact pr.lt)
  have e : 3 + l.length + 1 = 4 + l.length := by omega
  rw [e] at Rs rn row f2 f3 say
  rw [show tok (4 + l.length) = ⟨M.fBYTE, q⟩ by rw [← e]; exact tk] at say
  exact ⟨C.leaves R (by omega) Rs hop (Or.inl (by rw [← e]; exact f)) rn (fun c => by rw [row c, ← e, ite_eq_left f]; simp) f2 f3, by rw [← C.vals (4 + l.length) le_rfl (by omega)]; exact say⟩

/-- **Behind the end mark of a run** the machine rests at the next instruction, the run flag is off, and the code of a new line is told. -/
theorem stretch_stops (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (stop : r.next = none) (hop' : M.opOf (E.rom s.next.pc) ∈ runOps) (hN : 3 + (l ++ r.toks).length ≤ N) :
    Leaves E s.next x S (3 + (l ++ r.toks).length) false ∧ Tells (sigN x (3 + (l ++ r.toks).length)) ⟨20, 10⟩ := by
  have F := stretch_steps R L B ha hn h hop hr (p := 3 + (l ++ r.toks).length) (by omega) hN le_rfl
  obtain ⟨tok, σ, T, C⟩ := stretch_endless R L B (p := 3 + (l ++ r.toks).length) (by omega) hN F.1 ⟨M.fNT, 0⟩ (by decide)
  obtain ⟨m, j, e, I, f, lt, cl⟩ := before_end C.trace C.loaded (C.greedy (3 + (l ++ r.toks).length)) ha hn h hop hr le_rfl stop
  have m3 : 3 ≤ m := I.pos
  obtain ⟨Rs, rn, row, f2, f3⟩ := I.last C.trace C.loaded (Or.inr f) lt cl
  have say := (I.last_says C.trace C.loaded (Or.inr f) lt cl hop').2 f
  rw [← e] at Rs rn row f2 f3 say f
  exact ⟨C.leaves R (by omega) Rs hop' (Or.inr f) rn (fun c => by rw [row c, f]; rfl) f2 f3, by rw [← C.vals _ le_rfl (by omega)]; exact say⟩

end

end Chip
