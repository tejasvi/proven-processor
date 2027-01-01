/-
Chip.ChatText: a token of the text, between two runs or as a character that the machine has just printed.  The text buffer takes the first 16 bytes of every token of an open tool call, one row of four words for each token;
everything else stays, and the machine rests.
-/
import Chip.ChatIdle
import Chip.Conversation

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### what is caught of a tool call -/

/-- What the processor has caught of a tool call: whether a call is open, the number of tokens caught since it was opened, and the rows of the text buffer, each one a number of 128 bits. -/
structure Caught where
  on : Bool
  count : ℕ
  row : ℕ → ℕ

/-- **One token of the text.**  The token that opens a call clears the buffer.  The token that closes it ends the catching.  While a call is open, every other token is counted, and its first 16 bytes `txt q` go into the row with its
number; from the 80th token on always into row 80.  So of a call with more than 80 tokens the program sees the first 79 and, in row 80, the last one; the tokens between them are lost. -/
def Caught.add (txt : ℕ → ℕ) (c : Caught) (q : ℕ) : Caught :=
  if q = qOpen then ⟨true, 0, fun _ => 0⟩
  else if q = qClose then ⟨false, c.count, c.row⟩
  else if c.on = true then ⟨true, c.count + 1, fun r => if r = min (c.count + 1) 80 then txt q % 2 ^ 128 else c.row r⟩
  else c

/-- the buffer as the program sees it: word `i` is one of the four words of row `i / 4`, the lowest first -/
def Caught.text (c : Caught) (i : ℕ) : Word := BitVec.ofNat 32 (c.row (i / 4) / 2 ^ (32 * (i % 4)))

/-- behind a token that does not open a call, a call is open only if it was open before -/
theorem Caught.on_of {txt : ℕ → ℕ} {c : Caught} {q : ℕ} (e1 : q ≠ qOpen) (h : (c.add txt q).on = true) : q ≠ qClose ∧ c.on = true := by
  unfold Caught.add at h
  rw [ite_eq_right e1] at h
  by_cases e2 : q = qClose
  · rw [ite_eq_left e2] at h; simp at h
  rw [ite_eq_right e2] at h
  refine ⟨e2, ?_⟩
  by_contra e3
  rw [ite_eq_right e3] at h; exact e3 h

/-- the two words that a value head of the buffer holds in one row -/
theorem Caught.words (c : Caught) {r x : ℕ} (hx : x < 2) : twoWords c.text (2 * r + x) = c.row r / 2 ^ (64 * x) % 2 ^ 64 := by
  unfold twoWords Caught.text
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2 * (2 * r + x) / 4 = r by omega, show (2 * (2 * r + x) + 1) / 4 = r by omega, show 2 * (2 * r + x) % 4 = 2 * x by omega,
    show (2 * (2 * r + x) + 1) % 4 = 2 * x + 1 by omega]
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> norm_num <;> omega

/-- The row of the count holds `k`, as `128 / 2 ^ k`; or, from 80 tokens on, it may be empty.  No unit can tell the difference: in both cases all 80 marks are on. -/
def CapIs (S : St) (k : ℕ) : Prop := CntRow S k ∨ 80 ≤ k ∧ ∀ i, S 0 i = 0

/-- The states behind position `n` hold what was caught: the flag of an open call and, while one is open, the number of its tokens.  (The rows of the buffer stand in `Loaded`.)  Only the rows 1 to 80 exist. -/
structure Catching (c : Caught) (S : States) (n : ℕ) : Prop where
  flag : (c.on = false ∧ ∀ i, S 1 5 0 n 0 i = 0) ∨ ∀ i, S 1 5 0 n 0 i = bitRow 1 (if c.on then 1 else 0) i
  count : c.on = true → CapIs (S 3 0 0 n) c.count
  small : ∀ r, c.row r < 2 ^ 128
  edge : ∀ r, r = 0 ∨ 80 < r → c.row r = 0

theorem Catching.closed {c : Caught} {S : States} {n : ℕ} (C : Catching c S n) (h : c.on = false) : Closed S n := by
  rcases C.flag with ⟨_, e⟩ | e
  · exact Or.inl e
  · right; intro i; have := e i; rw [h] at this; simpa using this

/-- the states hold another text, if the rows of the buffer do -/
theorem Loaded.retext {E : M.Env} {s : M.State} {S : States} {t : ℕ → Word} (L : Loaded { E with text := t } s S) {u : ℕ → Word}
    (rows : ∀ x, x < 2 → ∀ r, 1 ≤ r → r ≤ 80 → (∀ c, S 19 0 x 2 r c = 0) ∧ twoWords u (2 * r + x) = 0 ∨ ∀ c, S 19 0 x 2 r c = bitRow 64 (twoWords u (2 * r + x)) c)
    (zero : ∀ i, i < 512 → (i < 4 ∨ 324 ≤ i) → u i = 0) : Loaded { E with text := u } s S where
  arm := L.arm
  cap := L.cap
  dig := L.dig
  text := rows
  text0 := zero
  pc := L.pc
  cnt0 := L.cnt0
  cnt1 := L.cnt1
  rom := L.rom
  reg := L.reg
  quo := L.quo
  drom := L.drom
  ram1 := L.ram1
  ram2 := L.ram2
  clean := L.clean

/-- the keys of the buffer, when `k + 1` tokens were caught: the one of row `k + 1` is 1, or of row 80 from there on -/
theorem capRow_val {σ : Val} {k : ℕ} (mk : ∀ m, m < 80 → σ (captId m) = B (m < k + 1)) : ∀ i, i < 80 → ev σ (capRow (i + 1)) = B (i = min (k + 1) 80 - 1) := by
  intro i hi
  unfold capRow
  rw [ev_append, ev_dim, Nat.add_sub_cancel, mk i hi]
  by_cases h : i + 1 < 80
  · rw [show Nat.blt (i + 1) 80 = true from Nat.blt_eq.mpr h]
    show _ + ev σ (smul (-1) (dim (captId (i + 1)))) = _
    rw [ev_smul, ev_dim, mk (i + 1) h]
    by_cases a : i < k + 1
    · by_cases c : i + 1 < k + 1
      · rw [B_true a, B_true c, B_false (by omega)]; norm_num
      · rw [B_true a, B_false c, B_true (by omega)]; norm_num
    · rw [B_false a, B_false (by omega), B_false (by omega)]; norm_num
  · rw [show Nat.blt (i + 1) 80 = false from by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h]
    show _ + ev σ [] = _
    rw [ev_nil, add_zero]; exact B_congr (by omega)

section
variable {txt : ℕ → ℕ} {σ : Vals} {S : States} {n q : ℕ} (H : TextAt txt σ S n q) (R : Reading σ S n)
include H R

omit R in
/-- an empty row of the count stays empty, but at the token that opens a call -/
theorem TextAt.capZero (e : q ≠ qOpen) (z : ∀ i, S 3 0 0 (n - 1) 0 i = 0) : ∀ i, S 3 0 0 n 0 i = 0 := by
  intro i
  have t0 : ev (σ n) isTCO = 0 := by rw [H.opens, B_false e]
  rw [H.state 3 0 0 _ rfl _ rfl]
  show stepSt σ n [pick 0 isTCO, pick 1 (neg isTCO)] (cntVH isTCO (dim capwId) 440) (S 3 0 0 (n - 1)) 0 i = 0
  unfold stepSt
  rw [cnt_keys H.one (Or.inl t0), ite_eq_right (c := ev (σ n) isTCO = 1) (by rw [t0]; norm_num), ite_eq_right (by simp), z, mul_zero]

omit R in
/-- the count at a caught token -/
theorem TextAt.capNext {b : Bool} {k : ℕ} (hb : ev (σ n) armed = B (b = true)) (e : q ≠ qOpen) (hb' : b = true) (hk : CapIs (S 3 0 0 (n - 1)) k) : CapIs (S 3 0 0 n) (k + 1) :=
  hk.imp (fun h => (H.count hb).2.2 e hb' k h) fun h => ⟨by omega, H.capZero e h.2⟩

/-- the marks of the number of caught tokens, at a token that is caught -/
theorem TextAt.capMarks {k : ℕ} (e : q ≠ qOpen) (hk : CapIs (S 3 0 0 n) k) (h1 : ∀ c, S 3 0 0 n 1 c = if c < 2 then 16777216 else 0) : ∀ m, m < 80 → σ n (captId m) = B (m < k) := by
  have h0 := H.one
  have t0 : ev (σ n) isTCO = 0 := by rw [H.opens, B_false e]
  have out : partOut σ n heads3 (fun j x => S 3 j x n) 440 = vhOut σ n [pick 0 (neg isTCO), pick 1 (neg isTCO)] (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) 440 := by
    simp only [partOut, heads3, numbered, List.sum_cons, List.sum_nil, add_zero, hd_cnt]
  rcases hk with hk | ⟨k80, z⟩
  swap
  · -- an empty row: every mark is on
    intro m hm
    have x0 : ev (σ n) xcap = 0 := by
      unfold xcap
      rw [ev_dim, R.made 3 440 rfl, show headsOf 3 = heads3 from rfl, out,
        vhOut_tab σ n 1 _ (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) (fun _ => cst 128) (fun _ => 440) rfl rfl 440, cnt_query h0 (Or.inl t0), ite_eq_right (c := ev (σ n) isTCO = 1) (by rw [t0]; norm_num)]
      simp only [Finset.sum_range_one, ite_true, ev_cst _ h0]
      rw [readCol_two (S 3 0 0 n) 0 1 2 16777216 (by norm_num) (by rw [z, h1]; norm_num), z, h1]; norm_num
    have node : (⟨captId m, thermo xcap isTCO m, 0⟩ : Node) ∈ nodes4 := by
      unfold nodes4
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl ((mem_cat 80).2 ⟨m, hm, List.mem_singleton.2 rfl⟩))))
    rw [Says.eqns_get (R.ff 4) node, B_true (by omega)]
    unfold thermo
    simp only [evS_cons, evS_nil, evU, ev_append, ev_neg (σ n) h0, ev_cst (σ n) h0, ev_smul, t0, x0]
    norm_num
  have r := cnt_read (S := S 3 0 0 n) (reset := isTCO) (stp := dim capwId) (dest := 440) h0 hk (fun _ => h1) (Or.inl t0)
  rw [ite_eq_right (c := ev (σ n) isTCO = 1) (by rw [t0]; norm_num)] at r
  exact capt_val h0 (R.ff 4) (Or.inr ⟨t0, by unfold xcap; rw [ev_dim, R.made 3 440 rfl, show headsOf 3 = heads3 from rfl, out, r]⟩)

/-- the row of the buffer that a caught token writes -/
theorem TextAt.capAt {b : Bool} {k : ℕ} (hb : ev (σ n) armed = B (b = true)) (e : q ≠ qOpen) (hb' : b = true) (hk : CapIs (S 3 0 0 (n - 1)) k) : rowsOn σ n textHead.k = [min (k + 1) 80] := by
  have h0 := H.one
  have z : ev (σ n) isTCO = 0 := by rw [H.opens, B_false e]
  have w1 : ev (σ n) (dim capwId) = 1 := by rw [ev_dim, H.caught hb, B_true ⟨hb', e⟩]
  have c1 : ∀ c, S 3 0 0 n 1 c = if c < 2 then 16777216 else 0 := by
    intro c; rw [H.state 3 0 0 _ rfl _ rfl]; exact cnt_still_row h0 z _ c
  have y := capRow_val (H.capMarks R e (H.capNext hb e hb' hk) c1)
  have := rowsOn_one (σ := σ) (n := n) (m := 80) (fun i => pick (i + 1) (capRow (i + 1))) (fun i => i + 1) (fun i => ev (σ n) (capRow (i + 1))) (fun _ _ => rfl) (fun i _ => chv_pick h0 _ _)
    (fun i hi => by rw [y i hi]; exact Lit.b _) (min (k + 1) 80 - 1) (by omega) (fun i hi => by rw [y i hi, B_eq_one])
  rw [textHead_eq]
  refine this.trans ?_
  show [min (k + 1) 80 - 1 + 1] = _
  rw [Nat.sub_add_cancel (by omega)]

/-- **The rows of the text buffer behind a token of the text**: cleared by the token that opens a call; the row of a caught token holds its first 16 bytes; every other row stays. -/
theorem TextAt.rows {b : Bool} {k : ℕ} (hb : ev (σ n) armed = B (b = true)) (hk : q ≠ qOpen → b = true → CapIs (S 3 0 0 (n - 1)) k) (x : ℕ) (hx : x < 2) (r : ℕ) :
    (q = qOpen → ∀ c, S 19 0 x n r c = 0) ∧ (q ≠ qOpen → ¬(b = true ∧ r = min (k + 1) 80) → ∀ c, S 19 0 x n r c = S 19 0 x (n - 1) r c) ∧
      (q ≠ qOpen → b = true → r = min (k + 1) 80 → ∀ c, S 19 0 x n r c = bitRow 64 (txt q / 2 ^ (64 * x) % 2 ^ 64) c) := by
  have h0 := H.one
  have w := H.caught hb
  have st := H.state 19 0 x textHead rfl (textVH x) (by rw [textHead_eq]; interval_cases x <;> rfl)
  have ea : ev (σ n) (textVH x).a = 238 * B (q = qOpen) := by show ev (σ n) (smul 238 isTCO) = _; rw [ev_smul, H.opens]; norm_num
  have gb : ev (σ n) (textVH x).b = 256 * B (b = true ∧ q ≠ qOpen) - 128 := by show ev (σ n) (gateB (dim capwId)) = _; rw [ev_gateB h0, ev_dim, w]
  refine ⟨fun e c => ?_, fun e hr c => ?_, fun e hb' hr c => ?_⟩
  · rw [st]; unfold stepSt
    rw [ite_eq_right (fun h => by have := h.2; rw [gb, B_false (fun h => h.2 e)] at this; norm_num at this), ea, B_true e]; norm_num [fade]
  · rw [st]; unfold stepSt
    rw [ite_eq_right (fun h => ?_), ea, B_false e]
    · norm_num [fade]
    · have hb' : b = true := by
        by_contra hc
        have := h.2; rw [gb, B_false (fun h => hc h.1)] at this; norm_num at this
      have m := h.1
      rw [H.capAt R hb e hb' (hk e hb'), List.mem_singleton] at m
      exact hr ⟨hb', m⟩
  · rw [st]; unfold stepSt
    rw [ite_eq_left ⟨by rw [H.capAt R hb e hb' (hk e hb'), List.mem_singleton]; exact hr, by rw [gb, B_true ⟨hb', e⟩]; norm_num⟩]
    refine newRow_bits (m := 64) (ch := fun c => bitCh (2 + c) (dim (158 + 8 * (8 * x + c / 8) + c % 8))) h0 (fun _ _ => rfl) (fun i hi => ?_) c
    unfold bitCh
    rw [chv_now, ev_smul, show 158 + 8 * (8 * x + i / 8) + i % 8 = 158 + (64 * x + i) by omega, H.byteBit (64 * x + i) (by omega)]
    rw [show ((128 : ℤ) : ℚ) = 128 by norm_num]
    congr 1; apply B_congr
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]; simp [hi]

/-- **A token of the text keeps the machine's state and catches the token**: the states behind it hold the same machine state and the text buffer that `Caught.add` says.  The one condition: an open call has at most 80 tokens, or the row of the
count is empty. -/
theorem TextAt.add {E : M.Env} {s : M.State} {c : Caught} (C : Catching c S (n - 1)) (L : Loaded { E with text := c.text } s (shiftS (n - 1) S)) (short : (c.add txt q).on = true → (c.add txt q).count ≤ 80 ∨ q ≠ qOpen ∧ ∀ i, S 3 0 0 (n - 1) 0 i = 0) :
    Catching (c.add txt q) S n ∧ Loaded { E with text := (c.add txt q).text } s (shiftS n S) := by
  obtain ⟨a1, a2, a3⟩ := H.arm
  -- the three cases of the definition
  have d1 : q = qOpen → c.add txt q = ⟨true, 0, fun _ => 0⟩ := fun e => by unfold Caught.add; rw [ite_eq_left e]
  have d2 : q = qClose → c.add txt q = ⟨false, c.count, c.row⟩ := fun e => by unfold Caught.add; rw [ite_eq_right (by rw [e]; decide), ite_eq_left e]
  have d3 : q ≠ qOpen → q ≠ qClose → c.on = true → c.add txt q = ⟨true, c.count + 1, fun r => if r = min (c.count + 1) 80 then txt q % 2 ^ 128 else c.row r⟩ :=
    fun e1 e2 e3 => by unfold Caught.add; rw [ite_eq_right e1, ite_eq_right e2, ite_eq_left e3]
  have d4 : q ≠ qOpen → q ≠ qClose → c.on = false → c.add txt q = c := fun e1 e2 e3 => by unfold Caught.add; rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right (by rw [e3]; simp)]
  have on_of : q ≠ qOpen → (c.add txt q).on = true → q ≠ qClose ∧ c.on = true := Caught.on_of
  have flag : ((c.add txt q).on = false ∧ ∀ i, S 1 5 0 n 0 i = 0) ∨ ∀ i, S 1 5 0 n 0 i = bitRow 1 (if (c.add txt q).on then 1 else 0) i := by
    by_cases e1 : q = qOpen
    · right; rw [d1 e1]; exact a1 e1
    by_cases e2 : q = qClose
    · right; rw [d2 e2]; exact a2 e2
    have : (c.add txt q).on = c.on := by
      cases e3 : c.on with
      | true => rw [d3 e1 e2 e3]
      | false => rw [d4 e1 e2 e3, e3]
    rw [this, a3 e1 e2]; exact C.flag
  have arm := H.armed_of flag
  have cnt : (c.add txt q).on = true → CapIs (S 3 0 0 n) (c.add txt q).count := by
    intro h
    by_cases e1 : q = qOpen
    · rw [d1 e1]; exact Or.inl ((H.count arm).1 e1)
    obtain ⟨e2, e3⟩ := on_of e1 h
    have := H.capNext arm e1 h (C.count e3)
    rw [d3 e1 e2 e3]; exact this
  have hcap : (∀ i, S 3 0 0 n 0 i = 0) ∨ ∃ k, k ≤ 80 ∧ ∀ i, S 3 0 0 n 0 i = if i = 2 then 128 * (1 / 2) ^ k else 0 := by
    cases h : (c.add txt q).on with
    | true =>
      rcases short h with s | ⟨e1, z⟩
      · exact (cnt h).elim (fun r => Or.inr ⟨_, s, r⟩) fun r => Or.inl r.2
      · exact Or.inl (H.capZero e1 z)
    | false =>
      have e1 : q ≠ qOpen := fun e => by rw [d1 e] at h; simp at h
      have same := (H.count arm).2.1 e1 h
      have := L.cap
      simp only [shiftS_two] at this
      simp only [same]; exact this
  obtain ⟨t, K⟩ := H.loaded L hcap
  have small : ∀ r, (c.add txt q).row r < 2 ^ 128 := by
    intro r
    unfold Caught.add
    split_ifs
    · show 0 < 2 ^ 128; norm_num
    · exact C.small r
    · show (if r = min (c.count + 1) 80 then txt q % 2 ^ 128 else c.row r) < 2 ^ 128
      split_ifs
      · exact Nat.mod_lt _ (by norm_num)
      · exact C.small r
    · exact C.small r
  have edge : ∀ r, r = 0 ∨ 80 < r → (c.add txt q).row r = 0 := by
    intro r hr
    unfold Caught.add
    split_ifs
    · rfl
    · exact C.edge r hr
    · show (if r = min (c.count + 1) 80 then txt q % 2 ^ 128 else c.row r) = 0
      rw [ite_eq_right (by omega)]; exact C.edge r hr
    · exact C.edge r hr
  refine ⟨⟨flag, cnt, small, edge⟩, Loaded.retext (E := E) (t := t) K (fun x hx r r1 r2 => ?_) fun i hi h => ?_⟩
  · simp only [shiftS_two]
    rw [Caught.words _ hx]
    have old := L.text x hx r r1 r2
    simp only [shiftS_two] at old
    rw [Caught.words _ hx] at old
    obtain ⟨b1, b2, b3⟩ := H.rows R arm (k := c.count) (fun e1 h => C.count (on_of e1 h).2) x hx r
    by_cases e1 : q = qOpen
    · left; rw [d1 e1]; exact ⟨b1 e1, by simp⟩
    by_cases h : (c.add txt q).on = true ∧ r = min (c.count + 1) 80
    · obtain ⟨e2, e3⟩ := on_of e1 h.1
      right; intro i
      rw [b3 e1 h.1 h.2 i, d3 e1 e2 e3]
      show _ = bitRow 64 ((if r = min (c.count + 1) 80 then txt q % 2 ^ 128 else c.row r) / 2 ^ (64 * x) % 2 ^ 64) i
      rw [ite_eq_left h.2]
      congr 1
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> norm_num
      omega
    · have e : (c.add txt q).row r = c.row r := by
        by_cases e2 : q = qClose
        · rw [d2 e2]
        cases e3 : c.on with
        | true =>
          have : (c.add txt q).on = true := by rw [d3 e1 e2 e3]
          rw [d3 e1 e2 e3]
          show (if r = min (c.count + 1) 80 then txt q % 2 ^ 128 else c.row r) = _
          exact ite_eq_right fun hr => h ⟨this, hr⟩
        | false => rw [d4 e1 e2 e3]
      rw [e]; simp only [b2 e1 h]; exact old
  · show BitVec.ofNat 32 ((c.add txt q).row (i / 4) / 2 ^ (32 * (i % 4))) = 0
    rw [edge (i / 4) (by omega), Nat.zero_div]; rfl

end

/-! ### the machine rests at a token of the text -/

/-- The two counters of a record behind position `n`, outside a record: they stand at 0; or, before the first run of a conversation, they were never written (`far`). -/
def Zeroed (far : Bool) (S : States) (n : ℕ) : Prop := ∀ j, j = 2 ∨ j = 3 → ∀ c, S 1 j 0 n 0 c = if far = true then 0 else if c = 2 then 128 else 0

theorem zeroed_reset {S : States} {n : ℕ} (h2 : S 1 2 0 n = justReset) (h3 : S 1 3 0 n = justReset) : Zeroed false S n := by
  intro j hj c
  rcases hj with rfl | rfl
  · rw [h2]; simp [justReset]
  · rw [h3]; simp [justReset]

/-- such a counter at a token that neither resets it nor counts: its row stays, and it reads 1, or 0 if it was never written -/
theorem still_read {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} {S S' : St} (h0 : σ n 0 = 1) (hr : ev (σ n) reset = 0) (hs : ev (σ n) stp = 0)
    (st : S' = stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S) {far : Bool} (hS : ∀ c, S 0 c = if far = true then 0 else if c = 2 then 128 else 0) :
    (∀ c, S' 0 c = if far = true then 0 else if c = 2 then 128 else 0) ∧ vhOut σ n [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) S' dest = if far = true then 0 else 1 := by
  obtain ⟨a, b⟩ := cnt_still (reset := reset) (stp := stp) (dest := dest) S h0 hr hs
  rw [← st] at a b
  have a' : ∀ c, S' 0 c = if far = true then 0 else if c = 2 then 128 else 0 := fun c => by rw [a c, hS c]
  refine ⟨a', ?_⟩
  cases far with
  | false =>
    have := cnt_read (S := S') (reset := reset) (stp := stp) (dest := dest) (k := 0) h0 (fun c => by rw [a' c]; simp) (fun _ => b) (Or.inl hr)
    rw [ite_eq_right (c := ev (σ n) reset = 1) (by rw [hr]; norm_num)] at this
    rw [this]; simp
  | true =>
    have a0 : ∀ c, S' 0 c = 0 := fun c => by rw [a' c]; simp
    rw [vhOut_tab σ n 1 _ (cntVH reset stp dest) S' (fun _ => cst 128) (fun _ => dest) rfl rfl dest, cnt_query h0 (Or.inl hr), ite_eq_right (c := ev (σ n) reset = 1) (by rw [hr]; norm_num)]
    simp only [Finset.sum_range_one, ite_true, ev_cst _ h0]
    rw [readCol_two S' 0 1 2 16777216 (by norm_num) (by rw [a0, b]; norm_num), a0, b]; norm_num

/-- the marks of such a counter: none is on, or, if it was never written, all -/
theorem still_marks {σ : Val} (h0 : σ 0 = 1) {x reset : Form} (hr : ev σ reset = 0) {far : Bool} (hx : ev σ x = if far = true then 0 else 1) (m : ℕ) : evS σ (thermo x reset m) = 2 * B (far = true) := by
  cases far with
  | false =>
    rw [evS_thermo h0 (n := 0) (Or.inr ⟨hr, by rw [hx]; simp⟩), B_false (by omega), B_false (by simp)]
  | true =>
    rw [ite_eq_left rfl] at hx
    unfold thermo
    simp only [evS_cons, evS_nil, evU, ev_append, ev_neg σ h0, ev_cst σ h0, ev_smul, hr, hx]
    norm_num [B]

section
variable {σ : Vals} {S : States} {n : ℕ} (R : Reading σ S n)
include R

/-- the word index of the last jump, as it is read -/
theorem Reading.anchor {a : ℕ} (h : ∀ c, S 1 0 0 n 0 c = bitRow 16 a c) (i : ℕ) (hi : i < 16) : σ n (286 + i) = B (a.testBit i = true) := by
  have z4 : ∀ v, v ≠ 437 → vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isGO) (isGO ++ isHALT) (fun _ => 437)) (S 1 4 0 n) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest fun _ _ => Ne.symm hv)
  have z5 : ∀ v, v ≠ 438 → vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) (S 1 5 0 n) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest fun _ _ => Ne.symm hv)
  have zc : ∀ (r s : Form) (d x v : ℕ), v ≠ d → vhOut σ n [pick 0 (neg r), pick 1 (neg r)] (cntVH r s d) (S 1 x 0 n) v = 0 :=
    fun r s d x v hv => vhOut_zero _ _ _ _ _ _ (cnt_dest (Ne.symm hv))
  rw [R.made 1 (286 + i) (Or.inl ⟨by omega, by omega⟩), show headsOf 1 = heads1 from rfl, part1_out, zc isJR commitStep 302 1 _ (by omega), zc Chip.recStart (neg Chip.recStart ++ smul (-1) isText) 303 2 _ (by omega),
    zc Chip.vReset (neg Chip.vReset ++ smul (-1) isText) 304 3 _ (by omega), z4 _ (by omega), z5 _ (by omega)]
  have := reg_read (S := S 1 0 0 n) (f := fun i => pJ i ++ pR i) (g := isJR) (dest := fun i => 286 + i) R.one h i hi (fun j _ hj => by simpa using hj)
  simp only [add_zero]; exact this

/-- the run flag, as it is read -/
theorem Reading.runs {b : Bool} (h : (b = false ∧ ∀ c, S 1 4 0 n 0 c = 0) ∨ ∀ c, S 1 4 0 n 0 c = bitRow 1 (if b then 1 else 0) c) : ev (σ n) running = B (b = true) := by
  have z0 : ∀ v, (∀ i, i < 16 → 286 + i ≠ v) → vhOut σ n [pick 0 (cst 1)] (regVH 16 (fun i => pJ i ++ pR i) isJR (fun i => 286 + i)) (S 1 0 0 n) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest hv)
  have z5 : ∀ v, v ≠ 438 → vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) (S 1 5 0 n) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest fun _ _ => Ne.symm hv)
  have zc : ∀ (r s : Form) (d x v : ℕ), v ≠ d → vhOut σ n [pick 0 (neg r), pick 1 (neg r)] (cntVH r s d) (S 1 x 0 n) v = 0 :=
    fun r s d x v hv => vhOut_zero _ _ _ _ _ _ (cnt_dest (Ne.symm hv))
  unfold running
  rw [ev_dim, R.made 1 437 (Or.inr (Or.inl rfl)), show headsOf 1 = heads1 from rfl, part1_out, z0 _ (by omega), zc isJR commitStep 302 1 _ (by omega), zc Chip.recStart (neg Chip.recStart ++ smul (-1) isText) 303 2 _ (by omega),
    zc Chip.vReset (neg Chip.vReset ++ smul (-1) isText) 304 3 _ (by omega), z5 _ (by omega)]
  simp only [add_zero, zero_add]
  rcases h with ⟨rfl, h⟩ | h
  · rw [reg_read_empty R.one h 437]; simp [B]
  · have := reg_read (S := S 1 4 0 n) (f := fun _ => isGO) (g := isGO ++ isHALT) (dest := fun _ => 437) (m := 1) R.one h 0 (by norm_num) (fun j hj _ => by omega)
    beta_reduce at this
    rw [this]; cases b <;> simp [B]

end

section
variable {txt : ℕ → ℕ} {σ : Vals} {S : States} {n q : ℕ} (H : TextAt txt σ S n q) (R : Reading σ S n)
include H R

/-- **At a token of the text the machine rests**, whatever stands before it, as long as the two counters of a record stand at 0 or were never written. -/
theorem TextAt.rests {E : M.Env} {s : M.State} (L : Loaded E s (shiftS n S)) (ha : s.anchor < 65536) (hn : s.n ≤ 63) {far : Bool} (Z : Zeroed far S (n - 1)) : Resting E s σ S n far ∧ Zeroed far S n := by
  have h0 := H.one
  have z1 : ev (σ n) isJR = 0 := H.low isJR (by decide)
  have z2 : ev (σ n) recStart = 0 := H.low recStart (by decide)
  have z3 : ev (σ n) vReset = 0 := H.low vReset (by decide)
  have tx : ev (σ n) isText = 1 := by rw [H.isTxt]; simp [B]
  have w2 : ev (σ n) (neg recStart ++ smul (-1) isText) = 0 := by rw [ev_wait h0, z2, tx]; norm_num
  have w3 : ev (σ n) (neg vReset ++ smul (-1) isText) = 0 := by rw [ev_wait h0, z3, tx]; norm_num
  have s1 : S 1 1 0 n = stepSt σ n [pick 0 isJR, pick 1 (neg isJR)] (cntVH isJR commitStep 302) (S 1 1 0 (n - 1)) := H.state 1 1 0 _ rfl _ rfl
  have s2 : S 1 2 0 n = stepSt σ n [pick 0 recStart, pick 1 (neg recStart)] (cntVH recStart (neg recStart ++ smul (-1) isText) 303) (S 1 2 0 (n - 1)) := H.state 1 2 0 _ rfl _ rfl
  have s3 : S 1 3 0 n = stepSt σ n [pick 0 vReset, pick 1 (neg vReset)] (cntVH vReset (neg vReset ++ smul (-1) isText) 304) (S 1 3 0 (n - 1)) := H.state 1 3 0 _ rfl _ rfl
  obtain ⟨p1, p2, p3, _⟩ := part1_vals σ n (fun j x => S 1 j x n)
  have m1 := R.made 1 302 (Or.inl ⟨by norm_num, by norm_num⟩)
  have m2 := R.made 1 303 (Or.inl ⟨by norm_num, by norm_num⟩)
  have m3 := R.made 1 304 (Or.inl ⟨by norm_num, by norm_num⟩)
  rw [show headsOf 1 = heads1 from rfl] at m1 m2 m3
  obtain ⟨t2, v2⟩ := still_read h0 z2 w2 s2 (Z 2 (Or.inl rfl))
  obtain ⟨t3, v3⟩ := still_read h0 z3 w3 s3 (Z 3 (Or.inr rfl))
  have pc : ∀ c, S 1 0 0 n 0 c = bitRow 16 s.anchor c := fun c => by have := L.pc c; rwa [shiftS_two] at this
  have low : ∀ v, 0 < v → v < 132 → σ n v = 0 := fun v a b => by
    have := H.low [(v, 1)] (by intro e he; rw [List.mem_singleton.mp he]; exact ⟨a, b⟩)
    simpa [ev] using this
  refine ⟨{ here := R, loaded := L, anchor := ha, count := hn, quiet := fun v a b _ => low v a b, bits := fun v hv => ?_, pc := R.anchor pc, cnt := ?_, place := fun m hm => ?_, place' := fun m hm => ?_ }, ?_⟩
  · rcases hv with rfl | rfl | rfl | hv
    · exact Or.inl (low 7 (by norm_num) (by norm_num))
    · exact Or.inl (low 18 (by norm_num) (by norm_num))
    · have := H.closes
      rw [show ev (σ n) isTCC = σ n 157 from ev_dim _ _] at this
      rw [this]; unfold B; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl (low v (by omega) (by omega))
  · have cs := cnt_still (reset := isJR) (stp := commitStep) (dest := 302) (S 1 1 0 (n - 1)) h0 z1 (H.low commitStep (by decide))
    rw [← s1] at cs
    have c0 : CntRow (S 1 1 0 n) s.n := fun c => by have := L.cnt0 c; rwa [shiftS_two] at this
    have := cnt_read (S := S 1 1 0 n) (reset := isJR) (stp := commitStep) (dest := 302) h0 c0 (fun _ => cs.2) (Or.inl z1)
    rw [ite_eq_right (c := ev (σ n) isJR = 1) (by rw [z1]; norm_num)] at this
    rw [m1, p1]; exact this
  · have : (⟨jtId m, thermo xj recStart m, 0⟩ : Node) ∈ nodes2 := by
      unfold nodes2
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr ((mem_cat 66).2 ⟨m, hm, List.mem_singleton.2 rfl⟩)))
    have e := Says.eqns_get (R.ff 2) this
    rw [still_marks h0 z2 (far := far) (by unfold xj; rw [ev_dim, m2, p2]; exact v2) m] at e
    show σ n (jtId m) = _
    rw [e]; ring
  · have : (⟨vtId m, thermo xv vReset m, 0⟩ : Node) ∈ nodes2 := by
      unfold nodes2
      simp only [List.mem_append]
      exact Or.inl (Or.inr ((mem_cat 3).2 ⟨m, hm, List.mem_singleton.2 rfl⟩))
    have e := Says.eqns_get (R.ff 2) this
    rw [still_marks h0 z3 (far := far) (by unfold xv; rw [ev_dim, m3, p3]; exact v3) m] at e
    show σ n (vtId m) = _
    rw [e]; ring
  · intro j hj
    rcases hj with rfl | rfl
    · exact t2
    · exact t3

/-- **Outside a run the processor is silent at a token of the text**, but for the token that closes a tool call: behind this one it says the start token. -/
theorem TextAt.says {E : M.Env} {s : M.State} {far : Bool} (I : Resting E s σ S n far) (hop : M.opOf (E.rom s.pc) ∈ runOps) (off : (∀ c, S 1 4 0 (n - 1) 0 c = 0) ∨ ∀ c, S 1 4 0 (n - 1) 0 c = bitRow 1 0 c) :
    (q ≠ qClose → ∀ i, i < 21 → evS (σ n) (exitU i) = 0) ∧ (q = qClose → Tells (σ n) ⟨M.fGO, 0⟩) := by
  have h0 := H.one
  have stay : S 1 4 0 n = S 1 4 0 (n - 1) :=
    H.kept (l := 1) (j := 4) (x := 0) (v := regVH 1 (fun _ => isGO) (isGO ++ isHALT) fun _ => 437) rfl rfl rfl (g := isGO ++ isHALT) rfl (by decide)
  have run := R.runs (b := false) (by rw [stay]; exact off.imp (fun h => ⟨rfl, h⟩) id)
  have byte : ev (σ n) isBYTE = 0 := H.low isBYTE (by decide)
  have halt : ev (σ n) isHALT = 0 := H.low isHALT (by decide)
  have own := owner_val h0 (R.ff 2) (r := false = true) (h := False) (t := q = qClose) run (by rw [halt]; simp [B]) H.closes (by simp) (by simp)
  have reads := I.reads hop
  refine ⟨fun e => silent_code h0 (by rw [own]; exact B_false (by simp [e])) reads, fun e => tells_start h0 (by rw [own]; exact B_true (by simp [e])) reads byte halt (by rw [H.closes, B_true e])⟩

end

end Chip
