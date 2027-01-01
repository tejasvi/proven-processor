/-
Chip.ChatSharp: what the proof with rounding asks of the attention heads at one position, gathered in one statement, and proven for every kind of token: a token of the text, the last token of a stretch, and a token of a record.
-/
import Chip.ChatCrisp
import Chip.ChatChain
import Chip.FloatMain

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- **What the rounding proof asks of the heads at position `n`**, whatever the token there is. -/
structure HeadsSharp (σ : Vals) (S : States) (n : ℕ) : Prop where
  /-- queries, keys, gates and written numbers are sharp -/
  crisp : ∀ l, ∀ g ∈ headsOf l, ReadCrisp σ n g ∧ WriteCrisp σ n g
  /-- the pieces of a payload, over which some channels take a difference, are 0 or 1 at this position and at the three before it -/
  pieces : ∀ last, (last = isF1 ∨ last = isF2 ∨ last = isSS0 ++ isSS1) → ∀ k, k < 4 → ∀ i, i < 15 → ∃ z : ℤ, ev (σ (n - k)) (pieceF last i) = z ∧ 0 ≤ z ∧ z ≤ 1
  /-- each of the four counters is reset, or goes on by one step, or waits; and its value is what the head reads -/
  counter : ∀ l j g, cntHead l j = true → (headsOf l)[j]? = some g → ∃ reset stp dest, g = counterHead reset stp dest ∧ Halves (σ n) reset stp dest ∧
    σ n dest = vhOut σ n [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) (S l j 0 n) dest
  /-- a read-only table shows one pair of rows, or none -/
  pairs : ∀ l, l = 5 ∨ l = 7 ∨ l = 17 → ∀ g ∈ headsOf l, ∃ p, p < 64 ∧ (rowsOn σ n g.q = [] ∨ rowsOn σ n g.q = [p, p + 64])
  /-- the buffer for the text of a call is cleared only at the token that opens the call, and nothing is written into it there -/
  clear : ev (σ n) isTCO = 0 ∨ ∀ l, ∀ g ∈ headsOf l, ∀ v ∈ g.vh, v.a = smul 238 isTCO → ev (σ n) isTCO = 1 ∧ ev (σ n) v.b ≤ 0
  /-- the four counters by name -/
  four : FourCounters (σ n)
  /-- the marks of the digit registers -/
  seld : ∀ r, r < 8 → Bool01 (σ n) (dim (seldId r))

/-- The flags of the first parts are 0 or 1: run, open call, caught token, the 80 marks of the number of caught tokens, and the mark "the machine writes the next token". -/
def Flags (σ : Val) : Prop := ∀ v, (437 ≤ v ∧ v < 440) ∨ (441 ≤ v ∧ v < 521) ∨ v = 2917 → σ v = 0 ∨ σ v = 1

theorem B01 (p : Prop) [Decidable p] : B p = 0 ∨ B p = 1 := by unfold B; split_ifs; exacts [Or.inr rfl, Or.inl rfl]

/-- the marks of the number of caught tokens, at a token that does not open a call -/
theorem capt01 {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes4) (t0 : ev σ isTCO = 0) (h : σ 440 = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ 440 = 1 / 2 ^ k) (i : ℕ) (hi : i < 80) : σ (captId i) = 0 ∨ σ (captId i) = 1 := by
  rcases h with h | ⟨k, _, h⟩
  · right
    have m : (⟨captId i, thermo xcap isTCO i, 0⟩ : Node) ∈ nodes4 := by
      unfold nodes4; simp only [List.mem_append]
      repeat (first | exact Or.inl ((mem_cat 80).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
    have e := Says.eqns_get E m
    rw [still_marks h0 t0 (far := true) (by unfold xcap; rw [ev_dim, h]; simp) i] at e
    rw [e]; norm_num [B]
  · rw [capt_val h0 E (n := k) (Or.inr ⟨t0, by unfold xcap; rw [ev_dim, h, one_div_pow]⟩) i hi]; exact B01 _

/-! ### the pieces -/

/-- the difference form of a piece is 0 or 1 at every token -/
theorem Before.piece01 {σ : Val} (h : Before σ) {last : Form} (hl : last = isF1 ∨ last = isF2 ∨ last = isSS0 ++ isSS1) (i : ℕ) (hi : i < 15) : ∃ z : ℤ, ev σ (pieceF last i) = z ∧ 0 ≤ z ∧ z ≤ 1 := by
  obtain ⟨f, h1, h2⟩ := h.marks
  obtain ⟨b, hb⟩ := h2 i hi
  have eV : ev σ isV = B (f = 0) := by unfold isV; rw [ev_dim]; exact h1 0 (by norm_num)
  have eP : ev σ (pV i) = B (f = 0 ∧ b = true) := by unfold pV; rw [ev_dim]; exact hb
  have eL : ∃ y : ℤ, ev σ last = y ∧ 0 ≤ y ∧ y ≤ 1 ∧ (f = 0 → y = 0) := by
    rcases hl with rfl | rfl | rfl
    · unfold isF1; rw [ev_dim, h1 2 (by norm_num)]
      by_cases h : f = 2
      · exact ⟨1, by rw [B_true h]; norm_num, by norm_num, le_rfl, by omega⟩
      · exact ⟨0, by rw [B_false h]; norm_num, le_rfl, by norm_num, fun _ => rfl⟩
    · unfold isF2; rw [ev_dim, h1 3 (by norm_num)]
      by_cases h : f = 3
      · exact ⟨1, by rw [B_true h]; norm_num, by norm_num, le_rfl, by omega⟩
      · exact ⟨0, by rw [B_false h]; norm_num, le_rfl, by norm_num, fun _ => rfl⟩
    · unfold isSS0 isSS1; rw [ev_append, ev_dim, ev_dim, h1 15 (by norm_num), h1 16 (by norm_num)]
      by_cases h : f = 15
      · exact ⟨1, by rw [B_true h, B_false (by omega)]; norm_num, by norm_num, le_rfl, by omega⟩
      · by_cases h' : f = 16
        · exact ⟨1, by rw [B_false h, B_true h']; norm_num, by norm_num, le_rfl, by omega⟩
        · exact ⟨0, by rw [B_false h, B_false h']; norm_num, le_rfl, by norm_num, fun _ => rfl⟩
  obtain ⟨y, hy, y0, y1, y2⟩ := eL
  unfold pieceF
  rw [ev_append, ev_append, ev_smul, eP, hy, eV]
  by_cases h : f = 0
  · have := y2 h; subst this
    cases b
    · exact ⟨1, by rw [B_false (by simp), B_true h]; norm_num, by norm_num, le_rfl⟩
    · exact ⟨0, by rw [B_true ⟨h, rfl⟩, B_true h]; norm_num, le_rfl, by norm_num⟩
  · exact ⟨y, by rw [B_false fun x => h x.1, B_false h]; push_cast; ring, y0, y1⟩

/-- **The marks of the token at any position of a chat**: those of a token of the machine, or none. -/
theorem Chats.before_all {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S) (m : ℕ) : Before (sigN x m) := by
  by_cases h3 : m < 3
  · exact net_start R.net R.exist m h3
  have lt := R.exist m fun h => absurd h h3
  by_cases hq : ids m < 248320
  · left; intro v h1 h2
    rw [net_feat R.net R.exist (by omega) h1 (by omega)]; unfold rowFeat; rw [ite_eq_left hq]
    unfold textFeat textPat; rw [ite_eq_right (by omega), ite_eq_left h2, val_zero]
  · right
    exact ⟨tokOf (ids m - 248320), fun v h1 h2 => by rw [net_feat R.net R.exist (by omega) h1 (by omega)]; unfold rowFeat; rw [ite_eq_right hq, ite_eq_left lt]⟩

/-! ### the counters -/

/-- each counter reads what its head adds up -/
theorem counters_read {σ : Vals} {S : States} {n : ℕ} (R : Reading σ S n) (C : FourCounters (σ n)) (l j : ℕ) (g : HD) (hc : cntHead l j = true) (hg : (headsOf l)[j]? = some g) :
    ∃ reset stp dest, g = counterHead reset stp dest ∧ Halves (σ n) reset stp dest ∧ σ n dest = vhOut σ n [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) (S l j 0 n) dest := by
  have cases4 : (l = 1 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ l = 3 := by
    unfold cntHead at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨a, b⟩, c⟩ | a
    · have := Nat.le_of_ble_eq_true b; have := Nat.le_of_ble_eq_true c
      exact Or.inl ⟨Nat.eq_of_beq_eq_true a, by omega⟩
    · exact Or.inr (Nat.eq_of_beq_eq_true a)
  obtain ⟨p1, p2, p3, _⟩ := part1_vals σ n fun j w => S 1 j w n
  rcases cases4 with ⟨rfl, rfl | rfl | rfl⟩ | rfl
  · exact ⟨_, _, _, (Option.some.inj hg).symm, C.c302, by rw [R.made 1 302 (Or.inl ⟨by norm_num, by norm_num⟩)]; exact p1⟩
  · exact ⟨_, _, _, (Option.some.inj hg).symm, C.c303, by rw [R.made 1 303 (Or.inl ⟨by norm_num, by norm_num⟩)]; exact p2⟩
  · exact ⟨_, _, _, (Option.some.inj hg).symm, C.c304, by rw [R.made 1 304 (Or.inl ⟨by norm_num, by norm_num⟩)]; exact p3⟩
  · have j0 : j = 0 := by have := (List.getElem?_eq_some_iff.mp hg).1; have : j < 1 := this; omega
    subst j0
    exact ⟨_, _, _, (Option.some.inj hg).symm, C.c440, by rw [R.made 3 440 rfl, show headsOf 3 = heads3 from rfl]; simp only [partOut, heads3, numbered, List.sum_cons, List.sum_nil, add_zero, hd_cnt]⟩

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {n : ℕ} (hn : 3 ≤ n)
include T L hn

/-- the counters at a token of the machine, when what they read has the right size -/
theorem machine_counters (c302 : σ n 302 = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n 302 = 1 / 2 ^ k) (c303 : σ n 303 = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n 303 = 1 / 2 ^ k) (c304 : σ n 304 = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n 304 = 1 / 2 ^ k)
    (c440 : σ n 440 = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n 440 = 1 / 2 ^ k) : FourCounters (σ n) := by
  have h0 := T.one hn
  have place : ∀ {reset : Form} {p : Prop} [Decidable p], ev (σ n) reset = B p →
      (ev (σ n) reset = 0 → Bool01 (σ n) (neg reset ++ smul (-1) isText)) ∧ (ev (σ n) reset = 1 → ev (σ n) (neg reset ++ smul (-1) isText) = 0) := by
    intro reset p _ _
    have e' : ev (σ n) (neg reset ++ smul (-1) isText) = 1 - ev (σ n) reset := by rw [ev_wait h0, T.text0 hn]; ring
    exact ⟨fun h => Or.inr (by rw [e', h]; norm_num), fun h => by rw [e', h]; norm_num⟩
  exact ⟨⟨bool_of_B (T.jr hn), fun _ => bool_of_B (T.commit hn), fun h => by rw [T.commit hn]; exact B_false fun z => z.2 (B_eq_one.mp (T.jr hn ▸ h)), c302⟩,
    ⟨bool_of_B (T.recStart hn), (place (T.recStart hn)).1, (place (T.recStart hn)).2, c303⟩, ⟨bool_of_B (T.vReset hn), (place (T.vReset hn)).1, (place (T.vReset hn)).2, c304⟩,
    ⟨Or.inl (T.tco0 hn), fun _ => Or.inl (by rw [ev_dim]; exact Chip.capw0 T L hn), fun h => by rw [T.tco0 hn] at h; norm_num at h, c440⟩⟩

/-- … at a token that prints a character, and at the end mark -/
theorem last_counters {s : M.State} {far : Bool} (I : Resting E s σ S n far) (hf : (tok n).fam = M.fBYTE ∨ (tok n).fam = M.fHALT) : FourCounters (σ n) := by
  have f : (tok n).fam = 6 ∨ (tok n).fam = 17 := hf
  have bg : Tok.begins (tok n) := by
    unfold Tok.begins; left
    rcases f with f | f <;> simp [M.Tok.final, f, M.fHALT, M.fF0, M.fF1, M.fF2, M.fJ, M.fR, M.fBYTE, M.fNT, M.fST0, M.fST1, M.fSS0, M.fSS1]
  obtain ⟨_, r2, r3⟩ := front_reset T hn
  have e2 := r2 (by rw [T.recStart hn, B_true bg])
  have e3 := r3 (by rw [T.vReset hn, B_true (Or.inl bg)])
  unfold xj at e2; unfold xv at e3
  rw [ev_dim] at e2 e3
  refine machine_counters T L hn (Or.inr ⟨s.n, by have := I.count; omega, by rw [I.cnt, one_div_pow]⟩) (Or.inl e2) (Or.inl e3) ?_
  rcases cap_val T L L.cap hn with h | ⟨k, h1, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, h1, by rw [h, one_div_pow]⟩

end

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {n : ℕ} (hn : 3 ≤ n)
include T L hn

/-- the flags at a token that prints a character, and at the end mark -/
theorem last_flags (C : FourCounters (σ n)) (run : ev (σ n) running = B ((tok n).fam = M.fBYTE)) : Flags (σ n) := by
  have h0 := T.one hn
  have e17 : ev (σ n) isHALT = B ((tok n).fam = 17) := T.fam hn 17 (by norm_num)
  have own := owner_val h0 (T.ff _ hn 2) (r := (tok n).fam = M.fBYTE) (h := (tok n).fam = 17) (t := False) run e17 (by rw [T.tcc0 hn]; simp [B]) (by rintro ⟨a, b⟩; rw [b] at a; exact absurd a (by decide)) (by simp)
  intro v hv
  rcases hv with ⟨a, b⟩ | ⟨a, b⟩ | rfl
  · rcases (by omega : v = 437 ∨ v = 438 ∨ v = 439) with rfl | rfl | rfl
    · rw [show σ n 437 = ev (σ n) running from (ev_dim _ _).symm, run]; exact B01 _
    · have := armed_bool T L hn; unfold Bool01 at this; rw [show ev (σ n) armed = σ n 438 from ev_dim _ _] at this; exact this
    · exact Or.inl (Chip.capw0 T L hn)
  · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 80 ∧ v = 441 + i := ⟨v - 441, by omega, by omega⟩
    exact capt01 h0 (T.ff _ hn 4) (T.tco0 hn) C.c440.size i hi
  · rw [show σ n 2917 = _ from own]; exact B01 _

end

/-! ### the read-only tables -/

theorem Looks.pairs {σ : Vals} {n : ℕ} (K : Looks (σ n)) (l : ℕ) (hl : l = 5 ∨ l = 7 ∨ l = 17) : ∀ g ∈ headsOf l, ∃ p, p < 64 ∧ (rowsOn σ n g.q = [] ∨ rowsOn σ n g.q = [p, p + 64]) := by
  have h0 := K.one
  have rom : ∀ h, h < 32 → ∀ dest, ∃ p, p < 64 ∧ (rowsOn σ n (romHead h dest).q = [] ∨ rowsOn σ n (romHead h dest).q = [p, p + 64]) := by
    intro h hh dest
    obtain ⟨x, _, hx⟩ := K.index
    have hx : Bits (σ n) wF 16 x := hx
    refine ⟨x / 16 % 64, Nat.mod_lt _ (by norm_num), tbl_rows (rw' := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) h) h0 (hit := x / 2048 % 32 = h) (Nat.mod_lt _ (by norm_num)) fun i hi => ?_⟩
    obtain ⟨a1, a2⟩ := lits_row h0 hx 4 6 i (by norm_num) (by norm_num; omega)
    obtain ⟨b1, b2⟩ := lits_row h0 hx 11 5 h (by norm_num) (by norm_num; omega)
    refine ⟨lits_append a1 b1, ?_⟩
    rw [all_append, a2, b2]; norm_num; constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩
  intro g hg
  rcases hl with rfl | rfl | rfl
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => romHead h fun b => 2918 + b) from hg); exact rom i (by omega) _
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => romHead (16 + h) fun b => 562 + b) from hg); exact rom (16 + i) (by omega) _
  · obtain ⟨h, hh, rfl⟩ := mem_tab (show g ∈ tab 16 dromHead from hg)
    obtain ⟨e, _, he⟩ := K.address
    refine ⟨e / 64 % 64, Nat.mod_lt _ (by norm_num), tbl_rows (rw' := fun p => litsOf (row EA 6 6) p ++ litsOf (row EA 13 4) h) h0 (hit := e / 8192 % 16 = h) (Nat.mod_lt _ (by norm_num)) fun j hj => ?_⟩
    obtain ⟨a1, a2⟩ := lits_row h0 he 6 6 j (by norm_num) (by norm_num; omega)
    obtain ⟨b1, b2⟩ := lits_row h0 he 13 4 h (by norm_num) (by norm_num; omega)
    refine ⟨lits_append a1 b1, ?_⟩
    rw [all_append, a2, b2]; norm_num; constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩

theorem Site.pairs {σ : Vals} {n : ℕ} (hS : Site (σ n)) (l : ℕ) (hl : l = 5 ∨ l = 7 ∨ l = 17) : ∀ g ∈ headsOf l, ∃ p, p < 64 ∧ (rowsOn σ n g.q = [] ∨ rowsOn σ n g.q = [p, p + 64]) := by
  intro g hg
  rcases hl with rfl | rfl | rfl
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => romHead h fun b => 2918 + b) from hg); exact rom_rows hS i (by omega) _
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => romHead (16 + h) fun b => 562 + b) from hg); exact rom_rows hS (16 + i) (by omega) _
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 dromHead from hg); exact drom_rows hS i hi

/-! ### the buffer at the token that opens a call -/

/-- only the text buffer is cleared as a whole -/
theorem clear_only (l : ℕ) (h19 : l ≠ 19) : ∀ g ∈ headsOf l, ∀ v ∈ g.vh, v.a ≠ smul 238 isTCO := by
  have key : ∀ hs : List HD, (hs.all fun g => g.vh.all fun v => decide (v.a ≠ smul 238 isTCO)) = true → ∀ g ∈ hs, ∀ v ∈ g.vh, v.a ≠ smul 238 isTCO := fun hs h g hg v hv =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h g hg) v hv)
  unfold headsOf
  split
  · exact key _ (by decide +kernel)
  · exact key _ (by decide +kernel)
  · exact key _ (by decide +kernel)
  · exact key _ (by decide +kernel)
  · exact key _ (by decide +kernel)
  · exact key _ (by decide +kernel)
  · exact key _ (by decide +kernel)
  · exact key _ (by decide +kernel)
  · exact key _ (by decide +kernel)
  · exact absurd rfl h19
  · intro g hg; simp at hg

/-! ### a token of the text -/

/-- What the states hold before a token of the text: the machine state `s`, what was caught of a tool call, the run flag, and the two counters of a record at 0, or never written. -/
structure Steady (E : M.Env) (s : M.State) (c : Caught) (S : States) (e : ℕ) (far : Bool) : Prop where
  loaded : Loaded { E with text := c.text } s (shiftS e S)
  caught : Catching c S e
  anchor : s.anchor < 65536
  count : s.n ≤ 63
  still : Zeroed far S e
  run : ∃ b : Bool, (b = false ∧ ∀ i, S 1 4 0 e 0 i = 0) ∨ ∀ i, S 1 4 0 e 0 i = bitRow 1 (if b then 1 else 0) i

/-- **At every token of the text the machine rests, and the heads are as the rounding proof asks.** -/
theorem Steady.text {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S) {E : M.Env} {s : M.State} {c : Caught} {e : ℕ} {far : Bool} (h2 : 2 ≤ e) (W : Steady E s c S e far)
    (hop : M.opOf (E.rom s.pc) ∈ runOps) (hq : ids (e + 1) < 248320) (short : (c.add txt (ids (e + 1))).on = true → (c.add txt (ids (e + 1))).count ≤ 80 ∨ ids (e + 1) ≠ qOpen ∧ ∀ i, S 3 0 0 e 0 i = 0) :
    Steady E s (c.add txt (ids (e + 1))) S (e + 1) far ∧ Resting { E with text := (c.add txt (ids (e + 1))).text } s (sigN x) S (e + 1) far ∧ HeadsSharp (sigN x) S (e + 1) ∧ Flags (sigN x (e + 1)) := by
  have H := R.textAt (n := e + 1) (by omega) hq
  have Rd := R.reading (n := e + 1) (by omega)
  obtain ⟨C, L⟩ := H.add Rd (E := E) (s := s) (c := c) W.caught W.loaded short
  obtain ⟨I, Z⟩ := H.rests Rd L W.anchor W.count W.still
  have hb := H.armed_of C.flag
  have K := I.looks hop
  have F := H.counters Rd I W.still hb
  have stay : S 1 4 0 (e + 1) = S 1 4 0 e :=
    H.kept (l := 1) (j := 4) (x := 0) (v := regVH 1 (fun _ => isGO) (isGO ++ isHALT) fun _ => 437) rfl rfl rfl (g := isGO ++ isHALT) rfl (by decide)
  have run' : ∃ b : Bool, (b = false ∧ ∀ i, S 1 4 0 (e + 1) 0 i = 0) ∨ ∀ i, S 1 4 0 (e + 1) 0 i = bitRow 1 (if b then 1 else 0) i := by rw [stay]; exact W.run
  refine ⟨⟨L, C, W.anchor, W.count, Z, run'⟩, I, ?_, ?_⟩
  swap
  · -- the flags
    obtain ⟨b, run'⟩ := run'
    have rn := Rd.runs run'
    have halt : ev (sigN x (e + 1)) isHALT = B False := by rw [H.low isHALT (by decide)]; simp [B]
    have own := owner_val H.one (Rd.ff 2) (r := b = true) (h := False) (t := ids (e + 1) = qClose) rn halt H.closes (by simp) (by simp)
    intro v hv
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · rcases (by omega : v = 437 ∨ v = 438 ∨ v = 439) with rfl | rfl | rfl
      · rw [show sigN x (e + 1) 437 = ev (sigN x (e + 1)) running from (ev_dim _ _).symm, rn]; exact B01 _
      · rw [show sigN x (e + 1) 438 = ev (sigN x (e + 1)) armed from (ev_dim _ _).symm, hb]; exact B01 _
      · rw [show sigN x (e + 1) 439 = _ from H.caught hb]; exact B01 _
    · obtain ⟨i, hi, rfl⟩ : ∃ i, i < 80 ∧ v = 441 + i := ⟨v - 441, by omega, by omega⟩
      by_cases e1 : ids (e + 1) = qOpen
      · rw [show sigN x (e + 1) (441 + i) = _ from capt_val H.one (Rd.ff 4) (n := 0) (Or.inl ⟨by rw [H.opens, B_true e1], rfl⟩) i hi]; exact B01 _
      · exact capt01 H.one (Rd.ff 4) (by rw [H.opens, B_false e1]) F.c440.size i hi
    · rw [show sigN x (e + 1) 2917 = _ from own]; exact B01 _
  refine ⟨H.crisp_all Rd I hop hb fun e1 h => W.caught.count (Caught.on_of e1 h).2, fun last hl k _ i hi => (R.before_all _).piece01 hl i hi, counters_read Rd F, K.pairs, ?_, F, K.seld⟩
  by_cases e1 : ids (e + 1) = qOpen
  · right
    intro l g hg v hv ha
    by_cases h19 : l = 19
    · subst h19
      rw [List.mem_singleton.mp (show g ∈ [textHead] from hg)] at hv
      obtain ⟨y, _, rfl⟩ := mem_tab hv
      refine ⟨by rw [H.opens, B_true e1], ?_⟩
      show ev (sigN x (e + 1)) (gateB (dim capwId)) ≤ 0
      rw [ev_gateB H.one, ev_dim, H.caught hb, B_false fun h => h.2 e1]; norm_num
    · exact absurd ha (clear_only l h19 g hg v hv)
  · left; rw [H.opens, B_false e1]

/-! ### from the endless run to the network -/

theorem chv_congr {σ τ : Vals} {n : ℕ} (h : ∀ k, k < 4 → σ (n - k) = τ (n - k)) (c : Ch) : chv σ n c = chv τ n c := by
  unfold chv
  have h0 := h 0 (by norm_num)
  rw [Nat.sub_zero] at h0
  rw [h0, h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]

/-- two lists of values that agree at a position, and in every channel of a head, make the same choices there -/
theorem crisp_same {σ τ : Vals} {n m : ℕ} {h : HD} (now : σ n = τ m) (hc : ∀ c, lagC c = true → chv σ n c = chv τ m c) (hl : lagH h = true) (H : ReadCrisp σ n h ∧ WriteCrisp σ n h) : ReadCrisp τ m h ∧ WriteCrisp τ m h := by
  unfold lagH at hl
  simp only [Bool.and_eq_true, List.all_eq_true] at hl
  obtain ⟨⟨hq, hk⟩, hv⟩ := hl
  obtain ⟨⟨r1, r2, r3⟩, ⟨w1, w2, w3, w4⟩⟩ := H
  have eq : rowsOn σ n h.q = rowsOn τ m h.q := rowsOn_two fun c h => hc c (hq c h)
  have ek : rowsOn σ n h.k = rowsOn τ m h.k := rowsOn_two fun c h => hc c (hk c h)
  refine ⟨⟨fun c h => by rw [← hc c (hq c h)]; exact r1 c h, by rw [← eq]; exact r2, fun v h p hp => by rw [← now]; exact r3 v h p hp⟩, ⟨fun v h => by rw [← now]; exact w1 v h, fun v h => by rw [← now]; exact w2 v h,
    fun v h ho => ?_, fun v h ho c hcv => ?_⟩⟩
  · rw [← now] at ho
    obtain ⟨a, b⟩ := w3 v h ho
    exact ⟨fun c h' => by rw [← hc c (hk c h')]; exact a c h', by rw [← ek]; exact b⟩
  · rw [← now] at ho
    rw [← hc c (hv v h c hcv)]; exact w4 v h ho c hcv

section
variable {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} {E : M.Env} {s0 : M.State} {p : ℕ} {d : Tok} {tok : ℕ → Tok} {σ : Vals} {T : States} (C : Continued ids x S E s0 p d tok σ T) {n : ℕ} (h3 : 3 ≤ n) (hp : n ≤ p)
  (go : n = 3 → ids 3 = idOf ⟨M.fGO, 0⟩)
include C h3 hp go

omit h3 in
theorem Continued.now : σ n = sigN x n := by
  by_cases h : n = 3
  · rcases C.first with ⟨_, e3⟩ | ⟨ch, _⟩
    · rw [h]; exact e3
    · rw [go h] at ch; unfold idOf at ch; omega
  · exact C.vals n hp h

omit h3 in
/-- what a channel gives in the endless run it gives in the network -/
theorem Continued.chan (c : Ch) (hc : lagC c = true) : chv σ n c = chv (sigN x) n c := by
  rcases C.first with ⟨_, e3⟩ | ⟨ch, e3⟩
  · refine chv_congr (fun k _ => ?_) c
    by_cases h : n - k = 3
    · rw [h]; exact e3
    · exact C.vals _ (by omega) h
  · have n3 : n ≠ 3 := fun h => by rw [go h] at ch; unfold idOf at ch; omega
    rw [show chv (sigN x) n c = chv (goAt (sigN x)) n c from (chv_lag hc n3).symm]
    refine chv_congr (fun k _ => ?_) c
    by_cases h : n - k = 3
    · rw [h, goAt_three]; exact e3
    · rw [goAt_ne h]; exact C.vals _ (by omega) h

/-- what the named circuit's endless run has at a position, the network has too -/
theorem Continued.sharp (R : Chats txt N ids x S) (cr : ∀ l, ∀ g ∈ headsOf l, ReadCrisp σ n g ∧ WriteCrisp σ n g) (ct : FourCounters (σ n))
    (pr : ∀ l, l = 5 ∨ l = 7 ∨ l = 17 → ∀ g ∈ headsOf l, ∃ p, p < 64 ∧ (rowsOn σ n g.q = [] ∨ rowsOn σ n g.q = [p, p + 64])) (sd : ∀ r, r < 8 → Bool01 (σ n) (dim (seldId r))) : HeadsSharp (sigN x) S n where
  crisp l g hg := crisp_same (C.now hp go) (C.chan hp go) (lagH_part l g hg) (cr l g hg)
  pieces last hl k _ i hi := (R.before_all _).piece01 hl i hi
  counter := counters_read (R.reading h3) (by rw [← C.now hp go]; exact ct)
  pairs l hl g hg := by
    have q : rowsOn σ n g.q = rowsOn (sigN x) n g.q := rowsOn_two fun c hc => C.chan hp go c (by
      have := lagH_part l g hg
      unfold lagH at this
      simp only [Bool.and_eq_true, List.all_eq_true] at this
      exact this.1.1 c hc)
    rw [← q]; exact pr l hl g hg
  clear := Or.inl (by rw [← C.now hp go]; exact C.trace.tco0 h3)
  four := by rw [← C.now hp go]; exact ct
  seld := by rw [← C.now hp go]; exact sd

end

/-! ### a token inside a record -/

section
variable {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (B : Begins ids S) {w : List Tok} (hw : MustSay E s0 w) {n : ℕ} (h3 : 3 ≤ n) (hN : n ≤ N)
  (hl : n < 3 + w.length)
include R L B hw h3 hN hl

/-- **Before the end of a stretch the next token of the machine is told**, at its tokens and at the character where it begins. -/
theorem stretch_told : (∃ t, Known t ∧ Tells (sigN x n) t) ∧ ∃ (d : Tok) (tok : ℕ → Tok) (σ : Vals) (T : States), Continued ids x S E s0 n d tok σ T := by
  have F := stretch_forced R L B (fun tok σ S' T L' G => (hw tok σ S' T L' G).1) n h3 hN (by omega)
  have hi : n - 3 < w.length := by omega
  obtain ⟨t, hget⟩ : ∃ t, w[n - 3]? = some t := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨d, hd, hne⟩ : ∃ d : Tok, Known d ∧ d ≠ t := by
    by_cases h : t = ⟨M.fNT, 0⟩
    · exact ⟨⟨M.fHALT, 0⟩, by decide, by rw [h]; decide⟩
    · exact ⟨⟨M.fNT, 0⟩, by decide, fun h' => h h'.symm⟩
  obtain ⟨tok, σ, T, C⟩ := stretch_endless R L B h3 hN F.1 d hd
  refine ⟨?_, d, tok, σ, T, C⟩
  have e := (hw tok σ T C.trace C.loaded C.greedy).1 (n - 3) t hget
  rw [show 4 + (n - 3) = n + 1 by omega] at e
  have told := C.told
  rw [e] at told
  obtain ⟨k, tl⟩ := told.resolve_right fun h => hne h.symm
  refine ⟨t, k, ?_⟩
  by_cases h : n = 3
  · subst h
    rcases C.first with ⟨_, e3⟩ | ⟨_, e3⟩
    · rw [← e3]; exact tl
    · rw [e3] at tl; exact tells_off.mp tl
  · rw [← C.vals n le_rfl h]; exact tl

/-- **At a token of a record** the values are those of a site, and the heads are as the rounding proof asks. -/
theorem stretch_inside (go : n = 3 → ids 3 = idOf ⟨M.fGO, 0⟩) : Site (sigN x n) ∧ HeadsSharp (sigN x) S n := by
  obtain ⟨_, d, tok, σ, T, C⟩ := stretch_told R L B hw h3 hN hl
  have st := (hw tok σ T C.trace C.loaded C.greedy).2
  have Sn := (st n h3 hl).1
  have cnt : ∀ {v : ℕ}, (v = 302 ∨ v = 303 ∨ v = 304 ∨ v = 440) → σ n v = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n v = 1 / 2 ^ k := fun h => Sn.1.counters h
  refine ⟨by rw [← C.now le_rfl go]; exact Sn, C.sharp h3 le_rfl go R (crisp_all C.trace h3 (fun m m1 m2 => (st m m1 (by omega)).1) (st n h3 hl).2)
    (machine_counters C.trace C.loaded h3 (cnt (Or.inl rfl)) (cnt (Or.inr (Or.inl rfl))) (cnt (Or.inr (Or.inr (Or.inl rfl)))) (cnt (Or.inr (Or.inr (Or.inr rfl))))) Sn.pairs ?_⟩
  obtain ⟨_, v, a, b, d', q, k, K⟩ := Sn
  exact seld_bool (E := ⟨fun _ => v, fun _ => 0, fun _ => 0⟩) (s := ⟨fun _ => 0, fun _ => 0, 0, 0⟩) C.trace h3 K.rom K.regB

end

end Chip
