/-
Chip.ChatReady: at a token that is no ordinary token of the machine (a token of the text, the token that prints a character, the end mark of a run) the values are ready for the rounding proof.  Most of them are the values at the
partner, a start token behind the same tables, where a run stands and all ranges are known.  The others are the values of the token itself, the flags and the counters of the first parts, and the word that a store would write.
-/
import Chip.ChatGood
import Chip.ChatSharp

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the partner is a position of a run -/

/-- **The partner's values are those of a position inside a run.** -/
theorem Resting.partner_site {E : M.Env} {s : M.State} {σ : Vals} {S : States} {n : ℕ} {far : Bool} (I : Resting E s σ S n far) (hop : M.opOf (E.rom s.pc) ∈ runOps) :
    ∃ τ : Val, Site τ ∧ ∀ v, v < 2954 → apart v = false → σ n v = τ v := by
  obtain ⟨τ, T, k, hk, tr, L, J, ⟨g, JM⟩, same⟩ := I.partner
  refine ⟨τ (3 + k), ?_, same⟩
  have hc : CapRow (T 3 0 0 2) := L.cap
  have k2 : k = 0 ∨ k = 66 := by rw [hk]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
  have place : k ≤ 15 ∨ k = 66 := by omega
  rcases List.mem_append.mp hop with h | h
  · have P := J.posIn tr L h
    obtain ⟨_, _, _, _, _, C⟩ := P.core
    obtain ⟨e, _, _, he⟩ := P.adder
    obtain ⟨_, h9, h10, _⟩ := baseFams_ok _ J.fam
    exact ⟨front_of tr L hc J.pos J.front J.anchor J.count J.jump0 J.begin0
      (fun h => h.elim J.begin0 fun h => by rcases h with h | h; exacts [absurd h h9, absurd h h10]) place (by show k ≤ 80; omega) J.ram1 he P.w (Nat.mod_lt _ (by norm_num)), _, _, _, _, _, _, C⟩
  · have fin : PosM (τ (3 + k)) E s k k (nextDigit (goPieces (3 + k))) (quoNow g 0) → Site (τ (3 + k)) := fun P => by
      obtain ⟨_, _, _, _, _, C⟩ := P.core
      exact ⟨front_of tr L hc JM.pos JM.front JM.anchor JM.count JM.jump0 (fun h => (JM.begin0 h).1) (fun h => h.elim (fun h => (JM.begin0 h).2) JM.quot0) place (by show k ≤ 80; omega) JM.ram1 P.adder0.2 P.w
        (Nat.mod_lt _ (by norm_num)), _, _, _, _, _, _, C⟩
    rcases k2 with rfl | rfl
    · exact fin (JM.posM tr L h (by norm_num) (by norm_num) (by norm_num))
    · exact fin (JM.posM_far tr L h (by norm_num))

/-! ### the values of the token itself -/

/-- the values that a row of the vocabulary gives to the marks, the payload and the text: 0 or 1, and at most one mark of a kind -/
theorem rowFeat_bit (txt : ℕ → ℕ) {q v : ℕ} (h : (0 < v ∧ v < 132) ∨ (153 ≤ v ∧ v ≠ 155 ∧ v < 286)) : rowFeat txt q v = 0 ∨ rowFeat txt q v = 1 := by
  unfold rowFeat
  split_ifs with h1 h2
  · have one : val16 16256 = 1 := by have := val_bitP true; simpa [bitP, B] using this
    have key : ∀ w : ℕ, (w = 0 ∨ w = 16256 ∨ ∃ b : Bool, w = bitP b) → val16 w = 0 ∨ val16 w = 1 := by
      rintro w (rfl | rfl | ⟨b, rfl⟩)
      · exact Or.inl val_zero
      · exact Or.inr one
      · rw [val_bitP]; exact B_bit _
    refine key _ ?_
    unfold textPat
    rw [ite_eq_right (by omega)]
    split_ifs
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr ⟨_, rfl⟩) | omega
  · exact feat_bit _ (h.imp (fun h => h.2) fun h => ⟨h.1, h.2.1⟩)
  · exact Or.inl rfl
theorem rowFeat_code (txt : ℕ → ℕ) {q v : ℕ} (h1 : 132 ≤ v) (h2 : v < 153) : ∃ z : ℤ, rowFeat txt q v = z ∧ -128 ≤ z ∧ z ≤ 128 := by
  unfold rowFeat
  split_ifs with h3 h4
  · unfold textFeat textPat
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
    cases echo q with
    | none => exact ⟨0, by rw [val_zero]; simp, by norm_num, by norm_num⟩
    | some p =>
      simp only [val_signP]
      rcases B_bit (codeBit 20 p (v - 132) = true) with h | h <;> rw [h]
      · exact ⟨-128, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨128, by norm_num, by norm_num, by norm_num⟩
  · rcases feat_codeVal (tokOf (q - 248320)) h1 h2 with h | h <;> rw [h]
    · exact ⟨128, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨-128, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, by simp, by norm_num, by norm_num⟩
theorem rowFeat_kinds (txt : ℕ → ℕ) (q : ℕ) : OneOf (rowFeat txt q) 1 20 := by
  obtain ⟨f, h, _⟩ := (row_before txt q).marks
  exact ⟨f, fun i hi => by rw [show 1 + i = i + 1 by omega, h i hi]; exact B_congr eq_comm⟩

/-! ### what the kernel compares -/

/-- the table of ranges has room for a 0 or a 1 in every value of `apart` but the code, the marker and three counters -/
theorem apart_room : ((List.range 2954).all fun v => !apart v || special v || (Nat.beq (rgV v).k 0 && decide ((rgV v).lo ≤ 0) && decide (1 ≤ (rgV v).hi))) = true := by decide +kernel
/-- the ties between numbers and their high digits, the operation marks and the third register speak of values that a position shares with its partner -/
theorem ties_shared : ((List.range 2954).all fun h => (factsAt h).all fun c => !apart h && c.2.all fun t => !apart t.1 && Nat.blt t.1 2954) = true ∧ ((List.range 59).all fun i => !apart (566 + i)) = true ∧
    ((List.range 32).all fun i => shared (Chip.C i)) = true := by decide +kernel

theorem factsAt_far {h : ℕ} (hh : 2954 ≤ h) : factsAt h = [] := by
  have b : ∀ m, m ≤ 2954 → Nat.blt h m = false := fun m hm => by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
  have e : Nat.beq h 1972 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  unfold factsAt
  rw [b 1546 (by norm_num), b 1972 (by norm_num), b 2085 (by norm_num), e, Bool.and_false, Bool.and_false, Bool.and_false, Bool.false_and]
  rfl

/-- the word that a store would write is made of bits, whatever the token is -/
theorem store_bits {σ : Val} (h0 : σ 0 = 1) (e10 : Eqns σ nodes10) (hC : ∀ i, i < 32 → Bool01 σ (Chip.C i)) (hV : Bool01 σ isV) (i : ℕ) (hi : i < 32) : σ (1743 + i) = 0 ∨ σ (1743 + i) = 1 := by
  have m : (⟨sdId i, tAnd [Chip.C i, neg isV], 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
  have := Says.eqns_get e10 m
  rw [Says.gate h0 (.cons (bool_B (hC i hi)) (.one (Says.ev_not h0 (bool_B hV))))] at this
  exact Bit.of_B (this.trans (by push_cast; ring))

/-! ### all together -/

/-- **At such a token the values are ready for the rounding proof.** -/
theorem Resting.ready {E : M.Env} {s : M.State} {σ : Vals} {S : States} {n : ℕ} {far : Bool} (I : Resting E s σ S n far) (hop : M.opOf (E.rom s.pc) ∈ runOps) (F : Flags (σ n)) (K : FourCounters (σ n))
    {txt : ℕ → ℕ} {q : ℕ} (row : ∀ v, 0 < v → v < 286 → σ n v = rowFeat txt q v) : Ready (plainTau (σ n)) := by
  obtain ⟨τ, hτ, same⟩ := I.partner_site hop
  have R := hτ.ready
  obtain ⟨a1, a2, a3⟩ := ties_shared
  have off : ∀ v, v ≠ 155 → plainTau (σ n) v = σ n v := fun v h => by unfold plainTau; exact ite_eq_right h
  have na : ∀ v, (!apart v) = true → apart v = false ∧ v ≠ 155 := fun v h => by
    have h : apart v = false := by simpa using h
    exact ⟨h, by rintro rfl; revert h; decide⟩
  have share : ∀ v, v < 2954 → (!apart v) = true → plainTau (σ n) v = τ v := fun v hv h => by obtain ⟨p, q⟩ := na v h; rw [off v q, same v hv p]
  obtain ⟨_, _, _, _, _, _, _, C⟩ := hτ
  refine ⟨fun v hv => ?_, ?_, ?_, fun h c hc => ?_⟩
  · -- the ranges
    by_cases ha : apart v = true
    swap
    · rw [share v hv (by simpa using ha)]; exact R.range v hv
    by_cases h155 : v = 155
    · subst h155
      obtain ⟨b1, b2, b3⟩ := rngB_ok cover_special.2.2.1
      unfold plainTau; rw [ite_eq_left rfl]
      exact ranged_int b3 (z := -1) (by norm_num) (by rw [b1]) (by rw [b2]; norm_num)
    rw [off v h155]
    have count : ∀ {reset stp : Form} {dest : ℕ}, Halves (σ n) reset stp dest → dest = 303 ∨ dest = 304 ∨ dest = 440 → Ranged (σ n dest) (rgV dest) := fun {reset stp dest} h hd => by
      have : KM < (rgV dest).k := by
        have := List.all_eq_true.mp cover_special.2.2.2.1 dest (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr hd)
        simpa [Nat.blt_eq] using this
      exact ⟨fun hk => absurd hk (by omega), fun _ => h.size⟩
    by_cases h3 : v = 303
    · subst h3; exact count K.c303 (Or.inl rfl)
    by_cases h4 : v = 304
    · subst h4; exact count K.c304 (Or.inr (Or.inl rfl))
    by_cases h44 : v = 440
    · subst h44; exact count K.c440 (Or.inr (Or.inr rfl))
    by_cases hcode : 132 ≤ v ∧ v < 153
    · obtain ⟨b1, b2, b3⟩ := rngB_ok (List.all_eq_true.mp cover_special.2.1 (v - 132) (List.mem_range.mpr (by omega)))
      rw [show 132 + (v - 132) = v by omega] at b1 b2 b3
      obtain ⟨z, e, z1, z2⟩ := rowFeat_code txt (q := q) hcode.1 hcode.2
      exact ranged_int b3 (z := z) (by rw [row v (by omega) (by omega), e]) (by rw [b1]; exact z1) (by rw [b2]; exact z2)
    -- all others are 0 or 1
    have bit : σ n v = 0 ∨ σ n v = 1 := by
      have hv' := ha
      simp only [apart, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at hv'
      by_cases low : v < 286
      · rw [row v (by omega) low]; exact rowFeat_bit txt (by omega)
      · by_cases st : 1743 ≤ v ∧ v < 1775
        · have hV : Bool01 (σ n) isV := by
            unfold Bool01 isV; rw [ev_dim, row 1 (by norm_num) (by norm_num)]; exact rowFeat_bit txt (Or.inl ⟨by norm_num, by norm_num⟩)
          have hC : ∀ i, i < 32 → Bool01 (σ n) (Chip.C i) := fun i hi => by
            have sh := List.all_eq_true.mp a3 i (List.mem_range.mpr hi)
            have := C.regC.bool' i hi
            unfold Bool01 at this ⊢; rwa [ev_shared same sh]
          have := store_bits I.here.one (I.here.ff 10) hC hV (v - 1743) (by omega)
          rwa [show 1743 + (v - 1743) = v by omega] at this
        · exact F v (by omega)
    have sp : special v = false := by
      rw [← Bool.not_eq_true]
      intro hs
      simp only [special, apart, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at hs ha
      omega
    have room := List.all_eq_true.mp apart_room v (List.mem_range.mpr hv)
    rw [ha, sp] at room
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at room
    obtain ⟨⟨k0, lo⟩, hi⟩ := room
    rcases bit with h | h
    · exact ranged_int (Nat.eq_of_beq_eq_true k0) (z := 0) (by rw [h]; simp) lo (by omega)
    · exact ranged_int (Nat.eq_of_beq_eq_true k0) (z := 1) (by rw [h]; simp) (by omega) hi
  · -- the operation marks
    obtain ⟨u, hu⟩ := R.ops
    exact ⟨u, fun i hi => by rw [share _ (by omega) (List.all_eq_true.mp a2 i (List.mem_range.mpr hi))]; exact hu i hi⟩
  · -- the marks of the kinds
    obtain ⟨f, hf⟩ := rowFeat_kinds txt q
    exact ⟨f, fun i hi => by rw [off _ (by omega), row _ (by omega) (by omega)]; exact hf i hi⟩
  · -- the ties
    have hh : h < 2954 := by
      by_contra hc'
      rw [factsAt_far (by omega)] at hc; simp at hc
    have t := List.all_eq_true.mp (List.all_eq_true.mp a1 h (List.mem_range.mpr hh)) c hc
    rw [Bool.and_eq_true] at t
    have e : factSum (plainTau (σ n)) h c = factSum τ h c := by
      have terms : (c.2.map fun p => (p.2 : ℚ) * plainTau (σ n) p.1) = c.2.map fun p => (p.2 : ℚ) * τ p.1 := List.map_congr_left fun p hp => by
        have := List.all_eq_true.mp t.2 p hp
        rw [Bool.and_eq_true, Nat.blt_eq] at this
        rw [share p.1 this.2 this.1]
      unfold factSum
      rw [share h hh t.1, terms]
    rw [e]; exact R.tied h c hc

/-! ### the last part -/

theorem rowFeat_text (txt : ℕ → ℕ) {q : ℕ} (h : q < 248320) : rowFeat txt q 153 = 1 ∧ rowFeat txt q 154 = 0 ∧ rowFeat txt q 155 = 1 / 2 ^ 40 := by
  have one : val16 16256 = 1 := by have := val_bitP true; simpa [bitP, B] using this
  unfold rowFeat textFeat
  rw [ite_eq_left h]
  exact ⟨one, val_zero, val_tau⟩
theorem rowFeat_machine (txt : ℕ → ℕ) {q : ℕ} (h1 : 248320 ≤ q) (h2 : q < 478644) : rowFeat txt q 153 = 0 ∧ rowFeat txt q 154 = 1 ∧ rowFeat txt q 155 = -1 := by
  unfold rowFeat
  rw [ite_eq_right (by omega), ite_eq_left h2]
  refine ⟨?_, ?_, feat_tau _⟩ <;> unfold Chip.feat <;> simp

/-- the marker of a token -/
theorem tau_row {σ : Val} {txt : ℕ → ℕ} {q : ℕ} (hq : q < 478644) (row : ∀ v, 0 < v → v < 286 → σ v = rowFeat txt q v) : TauOk (σ 155) := by
  rw [row 155 (by norm_num) (by norm_num)]
  by_cases h : q < 248320
  · exact Or.inr (rowFeat_text txt h).2.2
  · exact Or.inl (rowFeat_machine txt (by omega) hq).2.2

/-- the sums of the code: nothing is told, or a token -/
theorem told_code {σ : Val} (h : (∀ i, i < 21 → evS σ (exitU i) = 0) ∨ ∃ t : Tok, Tells σ t) : ∀ i, i < 21 → evS σ (exitU i) = 0 ∨ evS σ (exitU i) = 2 ∨ evS σ (exitU i) = -2 := by
  intro i hi
  rcases h with h | ⟨t, h⟩
  · exact Or.inl (h i hi)
  · have := h i hi
    rcases B_bit (codeBit t.fam t.pay i = true) with b | b <;> rw [b] at this
    · right; right; norm_num at this ⊢; linarith
    · right; left; norm_num at this ⊢; linarith

section
variable {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N' : Net row x S) (base : ∀ n, 3 ≤ n → RowBase (row n))
include N' base

/-- the last part at a token of the machine where the values are ready, whether a token is told or not -/
theorem last_chip {n : ℕ} (hn : 3 ≤ n) (Q : Ready (plainTau (sigN x n))) (t3 : sigN x n 153 = 0) (t4 : sigN x n 154 = 1) (t5 : sigN x n 155 = -1) (ow : sigN x n ownerId = 0 ∨ sigN x n ownerId = 1)
    (code : ∀ i, i < 21 → evS (sigN x n) (exitU i) = 0 ∨ evS (sigN x n) (exitU i) = 2 ∨ evS (sigN x n) (exitU i) = -2) {A : Arith} {x' y' : Col} (hx : ∀ s, s < 1408 → x' s = x n 22 s) (R : FFRun A (ff 22) x' y') :
    ∀ s, s < 1408 → y' s = x n 23 s := by
  have pt : plainTau (sigN x n) = sigN x n := by
    funext v; unfold plainTau; split_ifs with h
    · subst h; exact t5.symm
    · rfl
  rw [pt] at Q
  have z : sigN x n 4095 = 0 := by rw [sigN_at N' base hn]; simp [sig]
  have H : Holds (T0.own 22) (x n 22) (sigN x n) := by rw [sigN_at N' base hn]; exact tok_holds data_ok (net_early N' hn) (base n hn) 22 (by norm_num) le_rfl
  have next := (N'.at' n hn).ff 22 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, mu, ta, rest⟩ := exit_columns H z next
  refine ff_exact data_ok (by norm_num) le_rfl H z Q.range (fun _ => t3) (fun es => upC_sound Q z (by norm_num) H es) (parts_ok 22 (by norm_num) (by norm_num) (by norm_num)) next (fun s _ => ?_) hx R
  unfold rgN rgOut; rw [ite_eq_left rfl]
  by_cases h1 : 194 ≤ s ∧ s < 215
  · rw [ite_eq_left h1]
    have e := c (s - 194) (by omega)
    rw [show 194 + (s - 194) = s by omega] at e
    have key : ∃ y : ℤ, |y| ≤ 1 ∧ x n 23 s = y / 2 ^ 20 := by
      rcases code (s - 194) (by omega) with h | h | h <;> rw [h] at e
      · exact ⟨0, by norm_num, by rw [e]; norm_num⟩
      · exact ⟨1, by norm_num, by rw [e]; norm_num⟩
      · exact ⟨-1, by norm_num, by rw [e]; norm_num⟩
    obtain ⟨y, h2, h3⟩ := key
    have := abs_le.mp h2
    exact ⟨fun _ => ⟨y, h3, this.1, this.2⟩, ⟨y, -20, by omega, by norm_num, by norm_num, by rw [h3, zpow_neg]; norm_num; ring⟩⟩
  rw [ite_eq_right h1]
  by_cases h6 : s = 216
  · subst h6
    rw [ite_eq_left rfl, mu, t4]
    exact ⟨fun _ => ⟨1, by norm_num, le_rfl, le_rfl⟩, by simpa using short_int (z := 1) (by norm_num)⟩
  rw [ite_eq_right h6]
  have zero : x n 23 s = 0 := by
    by_cases h7 : s = 217
    · subst h7
      have t1 : ev (sigN x n) isText = B False := by unfold isText; rw [ev_dim, t3, B_false id]
      have t2 : ev (sigN x n) muF = 1 := by unfold muF; rw [ev_dim]; exact t4
      have t6 : sigN x n tauId = -1 := t5
      rw [ta, t6]
      rcases ow with h | h
      · rw [exit_tau H.one (o := False) (t := False) (by rw [h, B_false id]) t1, t2, B_false fun h => h.1]; norm_num
      · rw [exit_tau H.one (o := True) (t := False) (by rw [h, B_true trivial]) t1, t2, B_false fun h => h.2]; norm_num
    · refine rest s ?_
      unfold keepCol
      have a : (Nat.ble 194 s && Nat.ble s 214) = false := by
        cases hb : (Nat.ble 194 s && Nat.ble s 214)
        · rfl
        · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb; omega
      have b : Nat.beq s 216 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h6
      have d : Nat.beq s 217 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h7
      rw [a, b, d]; rfl
  rw [zero]; exact ⟨fun _ => ⟨0, by norm_num, le_rfl, le_rfl⟩, short_zero⟩

/-- **The last part at any token where the values are ready**: at a token of the text and at a token of the machine, whether the machine writes the next token or not. -/
theorem last_any {n : ℕ} (hn : 3 ≤ n) (Q : Ready (plainTau (sigN x n))) {txt : ℕ → ℕ} {q : ℕ} (hq : q < 478644) (feat : ∀ v, 0 < v → v < 286 → sigN x n v = rowFeat txt q v) (ow : sigN x n ownerId = 0 ∨ sigN x n ownerId = 1)
    (told : (∀ i, i < 21 → evS (sigN x n) (exitU i) = 0) ∨ ∃ t : Tok, Tells (sigN x n) t) {A : Arith} {x' y' : Col} (hx : ∀ s, s < 1408 → x' s = x n 22 s) (R : FFRun A (ff 22) x' y') : ∀ s, s < 1408 → y' s = x n 23 s := by
  have a := feat 153 (by norm_num) (by norm_num)
  have b := feat 154 (by norm_num) (by norm_num)
  have c := feat 155 (by norm_num) (by norm_num)
  by_cases h : q < 248320
  · obtain ⟨p1, p2, p3⟩ := rowFeat_text txt h
    exact last_at N' base hn Q ⟨a.trans p1, b.trans p2, c.trans p3, ow, told_code told⟩ hx R
  · obtain ⟨p1, p2, p3⟩ := rowFeat_machine txt (q := q) (by omega) hq
    exact last_chip N' base hn Q (a.trans p1) (b.trans p2) (c.trans p3) ow (told_code told) hx R

end

end Chip
