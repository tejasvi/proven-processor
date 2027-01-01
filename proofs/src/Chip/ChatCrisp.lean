/-
Chip.ChatCrisp: clean choices at every token that is no ordinary token of the machine.  At a token of the text, at the token that prints a character and at the end mark of a run, every query, key and gate of every attention head is sharp,
as it is at the tokens of a record (Chip.CrispHeads).  Almost all heads write nothing there.
-/
import Chip.ChatText
import Chip.CrispHeads

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### what the queries read -/

/-- What the queries and the output gates of the parts 5 to 19 read at a resting position: the number of the next instruction, an address, the place in the record, the marks of the three register slots, of the quotient digits, and of the
digit file. -/
structure Looks (σ : Val) : Prop where
  one : σ 0 = 1
  index : ∃ x, x < 65536 ∧ Bits σ (d1 wId) 16 x
  address : ∃ e, e < 2 ^ 32 ∧ Bits σ EA 32 e
  place : ∃ j, ∀ m, m < 66 → σ (jtId m) = B (m < j)
  rs1 : ∃ a : ℕ, ∀ r, 1 ≤ r → r ≤ 31 → σ (rs1Id r) = B (a = r)
  rs2 : ∃ a : ℕ, ∀ r, 1 ≤ r → r ≤ 31 → σ (rs2Id r) = B (a = r)
  rd : ∃ a : ℕ, ∀ r, 1 ≤ r → r ≤ 31 → σ (rdId r) = B (a = r)
  nd : ∀ d, 1 ≤ d → d ≤ 8 → Bool01 σ (dim (ndId d))
  noDigit : ∀ r, r < 128 → σ (qrId r) = 0
  seld : ∀ r, r < 8 → Bool01 σ (dim (seldId r))

theorem shared_looks : (∀ k, k < 4 → shared (romB k) = true) ∧ (∀ i, i < 16 → shared (d1 wId i) = true) ∧ (∀ i, i < 32 → shared (EA i) = true) ∧ (∀ m, m < 66 → shared (dim (jtId m)) = true) ∧
    (∀ d, d < 9 → 1 ≤ d → shared (dim (ndId d)) = true) ∧ (∀ r, r < 128 → shared (dim (qrId r)) = true) ∧ ∀ r, r < 8 → shared (dim (seldId r)) = true := by decide +kernel

/-- a form over marks that are 0 at a resting position -/
def calmF (f : Form) : Bool := f.all fun p => Nat.blt 0 p.1 && Nat.blt p.1 132 && !apart p.1

section
variable {E : M.Env} {s : M.State} {σ : Vals} {S : States} {n : ℕ} {far : Bool} (I : Resting E s σ S n far)
include I

theorem Resting.calm0 {f : Form} (hf : calmF f = true) : ev (σ n) f = 0 := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    obtain ⟨d, c⟩ := p
    unfold calmF at hf ih
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf
    rw [ev_cons, ih hf.2, I.quiet d (by simpa [Nat.blt_eq] using hf.1.1.1) (by simpa [Nat.blt_eq] using hf.1.1.2) (by simpa using hf.1.2)]; ring

theorem Resting.looks (hop : M.opOf (E.rom s.pc) ∈ runOps) : Looks (σ n) := by
  obtain ⟨τ, T, k, hk, tr, L, J, ⟨g, JM⟩, same⟩ := I.partner
  have p := J.pos
  have core : ∃ a b d q k', Core (τ (3 + k)) (E.rom s.pc) a b d q k' := by
    rcases List.mem_append.mp hop with h | h
    · exact (J.posIn tr L h).core
    · by_cases f : far = true
      · rw [ite_eq_left f] at hk; subst hk; exact (JM.posM_far tr L h (by norm_num)).core
      · rw [ite_eq_right f] at hk; subst hk; exact (JM.posM tr L h (by norm_num) (by norm_num) (by norm_num)).core
  obtain ⟨a, b, d, q, k', C⟩ := core
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := shared_looks
  have sh : ∀ {f : Form}, shared f = true → ev (σ n) f = ev (τ (3 + k)) f := fun hf => ev_shared same hf
  have h0 := I.here.one
  have e8 : Eqns (σ n) nodes8 := I.here.ff 8
  have rom : ∀ k, k < 4 → ev (σ n) (romB k) = (M.byte (E.rom s.pc) k : ℚ) := fun k hk => by rw [sh (s1 k hk)]; exact C.rom k hk
  have q9 : (goPieces (3 + k)).fam ≠ 9 ∧ (goPieces (3 + k)).fam ≠ 10 := by unfold goPieces; split_ifs <;> decide
  have cj := count_j tr p J.front J.begin0
  have cv := count_v tr p J.front J.begin0 q9.1 q9.2
  refine { one := h0, index := ?_, address := ?_, place := ?_, rs1 := ⟨_, rs1_word h0 e8 rom⟩, rs2 := ⟨_, rs2_word h0 e8 rom⟩, rd := ⟨_, rd_word h0 e8 rom⟩, nd := fun d h1 h2 => ?_, noDigit := fun r hr => ?_, seld := fun r hr => ?_ }
  · obtain ⟨x, h1, h2⟩ := C.index
    exact ⟨x, h1, fun i hi => by rw [sh (s2 i hi)]; exact h2 i hi⟩
  · obtain ⟨e, h1, h2⟩ := C.address
    exact ⟨e, h1, fun i hi => by rw [sh (s3 i hi)]; exact h2 i hi⟩
  · obtain ⟨j, hj⟩ := C.place
    exact ⟨j, fun m hm => by have := sh (s4 m hm); rw [ev_dim, ev_dim] at this; rw [this]; exact hj m hm⟩
  · have e2 : Eqns (τ (3 + k)) nodes2 := tr.ff _ p 2
    have e4 : Eqns (τ (3 + k)) nodes4 := tr.ff _ p 4
    have := nd_val (tr.one p) e4 (jInt_val (tr.one p) e2 cj) (Nat.min_le_right _ _) (vInt_val (tr.one p) e2 cv) (Nat.min_le_right _ _) d h1 h2
    exact bool_of_B (by rw [sh (s5 d (by omega) h1), ev_dim]; exact this)
  · have := sh (s6 r hr); rw [ev_dim, ev_dim] at this; rw [this]; exact C.no_digit r hr
  · have hb := word_bytes tr L p J.front J.jump0 J.anchor J.count
    have := seld_bool tr p hb (ports tr p hb J.regs).2.1 r hr
    unfold Bool01 at this ⊢; rwa [sh (s7 r hr)]

end

/-! ### heads that write nothing -/

/-- a shut write side is sharp -/
theorem write_shut {σ : Vals} {n : ℕ} {h : HD} (hb : ∀ v ∈ h.vh, ∃ y : ℤ, ev (σ n) v.b = 256 * y - 128 ∧ y ≤ 0) (ha : ∀ v ∈ h.vh, ev (σ n) v.a = 0 ∨ ev (σ n) v.a = 110 ∨ ev (σ n) v.a = 238) : WriteCrisp σ n h := by
  have shut : ∀ v ∈ h.vh, ¬0 < ev (σ n) v.b := fun v hv h0 => by
    obtain ⟨y, e, hy⟩ := hb v hv
    have : (y : ℚ) ≤ 0 := by exact_mod_cast hy
    rw [e] at h0; linarith
  exact ⟨fun v hv => by obtain ⟨y, e, hy⟩ := hb v hv; rw [e]; exact sharp_lit ⟨y, rfl, by omega⟩, ha, fun v hv ho => absurd ho (shut v hv), fun v hv ho => absurd ho (shut v hv)⟩

section
variable {σ : Vals} {n : ℕ} (K : Looks (σ n))
include K

theorem Looks.rom (h : ℕ) (hh : h < 32) (dest : ℕ → ℕ) : ReadCrisp σ n (romHead h dest) ∧ WriteCrisp σ n (romHead h dest) := by
  have h0 := K.one
  obtain ⟨x, _, hx⟩ := K.index
  have hx : Bits (σ n) wF 16 x := hx
  refine crisp_tbl h0 (hit := x / 2048 % 32 = h) (p := x / 16 % 64) (fun i hi => ?_) fun a b y ha hb hy => ?_
  · obtain ⟨a1, a2⟩ := lits_row h0 hx 4 6 i (by norm_num) (by norm_num; omega)
    obtain ⟨b1, b2⟩ := lits_row h0 hx 11 5 h (by norm_num) (by norm_num; omega)
    refine ⟨lits_append a1 b1, ?_⟩
    rw [all_append, a2, b2]; norm_num; constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩
  · exact lits_append (lits_append (lits_row h0 hx 3 1 a (by norm_num) (by norm_num; omega)).1 (lits_row h0 hx 0 3 b (by norm_num) (by norm_num; omega)).1)
      (lits_row h0 hx 10 1 y (by norm_num) (by norm_num; omega)).1

theorem Looks.drom (h : ℕ) (hh : h < 16) : ReadCrisp σ n (dromHead h) ∧ WriteCrisp σ n (dromHead h) := by
  have h0 := K.one
  obtain ⟨e, _, he⟩ := K.address
  refine crisp_tbl h0 (hit := e / 8192 % 16 = h) (p := e / 64 % 64) (fun j hj => ?_) fun a b y ha hb hy => ?_
  · obtain ⟨a1, a2⟩ := lits_row h0 he 6 6 j (by norm_num) (by norm_num; omega)
    obtain ⟨b1, b2⟩ := lits_row h0 he 13 4 h (by norm_num) (by norm_num; omega)
    refine ⟨lits_append a1 b1, ?_⟩
    rw [all_append, a2, b2]; norm_num; constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩
  · exact lits_append (lits_append (lits_row h0 he 5 1 a (by norm_num) (by norm_num; omega)).1 (lits_row h0 he 2 3 b (by norm_num) (by norm_num; omega)).1)
      (lits_row h0 he 12 1 y (by norm_num) (by norm_num; omega)).1

theorem Looks.file {sel : ℕ → ℕ} {dest : ℕ → ℕ} {r1 : ℕ} (hsel : ∀ r, 1 ≤ r → r ≤ 31 → σ n (sel r) = B (r1 = r)) (z : ev (σ n) regGate = 0) : ReadCrisp σ n (fileHead sel dest) ∧ WriteCrisp σ n (fileHead sel dest) := by
  have h0 := K.one
  have vh : ∀ v ∈ (fileHead sel dest).vh, v = fileVH dest := fun v hv => List.mem_singleton.mp hv
  have hz : (fileVH dest).z = tab rcN fun j => (2 + j, cst 128) := numbered_tab (fun c (_ : RCol) => (c, cst 128)) regCols rc0 2
  refine ⟨⟨fun c hc => ?_, ?_, fun v hv p hp => ?_⟩, write_shut (fun v hv => ?_) fun v hv => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := mem_tab (show c ∈ tab 31 fun r => pick (r + 1) (dim (sel (r + 1))) from hc)
    rw [chv_pick h0, ev_dim, hsel (r + 1) (by omega) (by omega)]; exact sharp_lit (lit_B _)
  · refine le_trans (rows_le_one (fun r => pick (r + 1) (dim (sel (r + 1)))) (fun r => r + 1) (fun r => ev (σ n) (dim (sel (r + 1)))) (fun _ _ => rfl)
      (fun r _ => chv_pick h0 _ _) (fun r hr => by rw [ev_dim, hsel (r + 1) (by omega) (by omega)]; exact lit_B _) fun i j hi hj h1 h2 => ?_) (by norm_num)
    rw [ev_dim, hsel _ (by omega) (by omega), B_eq_one] at h1 h2; omega
  · rw [vh v hv, hz] at hp; obtain ⟨i, _, rfl⟩ := mem_tab hp; exact gate_one h0
  · rw [vh v hv]; exact ⟨0, by show ev (σ n) (gateB regGate) = _; rw [ev_gateB h0, z]; norm_num, le_rfl⟩
  · rw [vh v hv]; left; exact ev_nil _

theorem Looks.quo (h : ℕ) (hh : h < 4) (z : ev (σ n) isQD = 0) : ReadCrisp σ n (quoHead h) ∧ WriteCrisp σ n (quoHead h) := by
  have h0 := K.one
  obtain ⟨j, hj⟩ := K.place
  have vh : ∀ v ∈ (quoHead h).vh, ∃ e, e < 8 ∧ v = quoVH e := fun v hv => by
    rw [quoHead_eq] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
  refine ⟨⟨fun c hc => ?_, ?_, fun v hv p hp => ?_⟩, write_shut (fun v hv => ?_) fun v hv => ?_⟩
  · rw [List.mem_singleton.mp (show c ∈ [pick 0 (cst 1)] from hc), chv_pick h0, ev_cst _ h0]; left; norm_num
  · show (rowsOn σ n [pick 0 (cst 1)]).length ≤ 2; rw [row0_on h0]; simp
  · obtain ⟨e, he, rfl⟩ := vh v hv
    obtain ⟨c, hc, rfl⟩ := mem_tab hp
    obtain ⟨z, hz, z1⟩ := (K.nd (e + 1 + c / 4) (by omega) (by omega)).lit
    exact ⟨z, by rw [ev_smul, hz]; push_cast; ring, z1⟩
  · obtain ⟨e, he, rfl⟩ := vh v hv
    have g : ev (σ n) (quoVH e).b = 256 * (B (j = e + 2) - 1) - 128 := by
      show ev (σ n) (gateB (isQD ++ jEq (e + 2) ++ cst (-1))) = _
      rw [ev_gateB h0, ev_append, ev_append, z, ev_jEq h0 hj (by omega), ev_cst _ h0]; push_cast; ring
    by_cases y : j = e + 2
    · exact ⟨0, by rw [g, B_true y]; norm_num, le_rfl⟩
    · exact ⟨-1, by rw [g, B_false y]; norm_num, by norm_num⟩
  · obtain ⟨e, _, rfl⟩ := vh v hv; left; exact ev_nil _

theorem Looks.dig (port i : ℕ) (hp : port = 1 ∨ port = 2) (hi : i < 4) (z : ev (σ n) isBD = 0) : ReadCrisp σ n (digHead port i) ∧ WriteCrisp σ n (digHead port i) := by
  have h0 := K.one
  obtain ⟨j, hj⟩ := K.place
  have vh : ∀ v ∈ (digHead port i).vh, ∃ R, R < 8 ∧ v = digVH port R := fun v hv => by
    rw [digHead_eq] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
  refine ⟨⟨?_, ?_, fun v hv p hp' => ?_⟩, write_shut (fun v hv => ?_) fun v hv => ?_⟩
  · rcases hp with rfl | rfl
    · intro c hc
      obtain ⟨r, hr, rfl⟩ := mem_tab (show c ∈ tab 64 fun r => pick r (jEq r) from hc)
      rw [chv_pick h0, ev_jEq h0 hj (by omega)]; exact sharp_lit (lit_B _)
    · intro c hc
      obtain ⟨r, hr, rfl⟩ := mem_tab (show c ∈ tab 128 fun r => pick r (dim (qrId r)) from hc)
      rw [chv_pick h0, ev_dim, K.noDigit r hr]; exact sharp_lit Lit.zero
  · rcases hp with rfl | rfl
    · refine le_trans (rows_le_one (fun r => pick r (jEq r)) id (fun r => ev (σ n) (jEq r)) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
        (fun r hr => by rw [ev_jEq h0 hj (by omega)]; exact lit_B _) fun x y hx hy e1 e2 => ?_) (by norm_num)
      rw [ev_jEq h0 hj (by omega), B_eq_one] at e1 e2; omega
    · refine le_trans (rows_le_one (fun r => pick r (dim (qrId r))) id (fun r => ev (σ n) (dim (qrId r))) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
        (fun r hr => by rw [ev_dim, K.noDigit r hr]; exact Lit.zero) fun x y hx hy e1 e2 => ?_) (by norm_num)
      rw [ev_dim, K.noDigit x hx] at e1; norm_num at e1
  · obtain ⟨R, _, rfl⟩ := vh v hv
    obtain ⟨c, _, rfl⟩ := mem_tab hp'; exact gate_one h0
  · obtain ⟨R, hR, rfl⟩ := vh v hv
    have g : ev (σ n) (digVH port R).b = 256 * (ev (σ n) (dim (seldId R)) - 1) - 128 := by
      show ev (σ n) (gateB (isBD ++ dim (seldId R) ++ cst (-1))) = _
      rw [ev_gateB h0, ev_append, ev_append, z, ev_cst _ h0]; push_cast; ring
    rcases K.seld R hR with h | h
    · exact ⟨-1, by rw [g, h]; norm_num, by norm_num⟩
    · exact ⟨0, by rw [g, h]; norm_num, le_rfl⟩
  · obtain ⟨R, _, rfl⟩ := vh v hv; left; exact ev_nil _

theorem Looks.ram (h : ℕ) (hh : h < 32) (dest : ℕ → ℕ) (z0 : ev (σ n) (isST0 ++ isSS0) = 0) (z1 : ev (σ n) (isST1 ++ isSS1) = 0) : ReadCrisp σ n (ramHead h dest) ∧ WriteCrisp σ n (ramHead h dest) := by
  have h0 := K.one
  obtain ⟨e, _, he⟩ := K.address
  have vh : ∀ v ∈ (ramHead h dest).vh, ∃ x, x < 2 ∧ v = ramVH dest x := fun v hv => by
    rw [ramHead_eq] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩
  refine ⟨⟨fun c hc => ?_, ?_, fun v hv p hp => ?_⟩, write_shut (fun v hv => ?_) fun v hv => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := mem_tab (show c ∈ tab 128 fun r => pick r (andPre (ramSel h r)) from hc)
    rw [chv_pick h0]; exact sharp_lit (ev_andPre h0 _ (sel_lits h0 he hh hr).1).1
  · refine le_trans (rows_le_one (fun r => pick r (andPre (ramSel h r))) id (fun r => ev (σ n) (andPre (ramSel h r))) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
      (fun r hr => (ev_andPre h0 _ (sel_lits h0 he hh hr).1).1) fun x y hx hy e1 e2 => ?_) (by norm_num)
    have a1 := ((sel_lits h0 he hh hx).2.mp ((ev_andPre h0 _ (sel_lits h0 he hh hx).1).2.mp e1)).2
    have a2 := ((sel_lits h0 he hh hy).2.mp ((ev_andPre h0 _ (sel_lits h0 he hh hy).1).2.mp e2)).2
    omega
  · obtain ⟨x, hx, rfl⟩ := vh v hv
    obtain ⟨c, _, rfl⟩ := mem_tab hp
    have b6 := he.bool (i := 6) (by norm_num)
    obtain ⟨z, hz, z1⟩ : Lit (ev (σ n) (bif Nat.beq x 0 then neg (EA 6) else EA 6)) := by
      interval_cases x
      · show Lit (ev (σ n) (neg (EA 6))); rw [ev_neg _ h0]
        rcases b6 with h | h <;> rw [h]
        · exact ⟨1, by norm_num, le_rfl⟩
        · exact ⟨0, by norm_num, by norm_num⟩
      · exact b6.lit
    exact ⟨z, by show ev (σ n) (smul 128 (bif Nat.beq x 0 then neg (EA 6) else EA 6)) = _; rw [ev_smul, hz]; push_cast; ring, z1⟩
  · obtain ⟨x, hx, rfl⟩ := vh v hv
    refine ⟨0, ?_, le_rfl⟩
    interval_cases x
    · show ev (σ n) (gateB (isST0 ++ isSS0)) = _; rw [ev_gateB h0, z0]; norm_num
    · show ev (σ n) (gateB (isST1 ++ isSS1)) = _; rw [ev_gateB h0, z1]; norm_num
  · obtain ⟨x, _, rfl⟩ := vh v hv; left; exact ev_nil _

/-- the read side of the text buffer -/
theorem Looks.textRead : ReadCrisp σ n textHead := by
  have h0 := K.one
  obtain ⟨e, _, he⟩ := K.address
  have ts : ∀ f ∈ tsel, Lit (ev (σ n) f) := ((Says.nots h0 he 11 4 (by norm_num)).cons (he 15 (by norm_num))).lit
  have ls : ∀ i, i < 80 → ∀ f ∈ litsOf (row EA 4 7) (i + 1) ++ tsel, Lit (ev (σ n) f) := fun i hi =>
    lits_append (lits_row h0 he 4 7 (i + 1) (by norm_num) (by norm_num; omega)).1 ts
  refine ⟨fun c hc => ?_, ?_, fun v hv p hp => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show c ∈ textQ from hc)
    rw [chv_pick h0]; exact sharp_lit (ev_andPre h0 _ (ls i hi)).1
  · refine le_trans (rows_le_one (fun i => pick (i + 1) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel))) (fun i => i + 1)
      (fun i => ev (σ n) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel))) (fun _ _ => rfl) (fun i _ => chv_pick h0 _ _) (fun i hi => (ev_andPre h0 _ (ls i hi)).1)
      fun x y hx hy e1 e2 => ?_) (by norm_num)
    have a1 := (lits_row h0 he 4 7 (x + 1) (by norm_num) (by norm_num; omega)).2.mp ((all_append _ _ _).mp ((ev_andPre h0 _ (ls x hx)).2.mp e1)).1
    have a2 := (lits_row h0 he 4 7 (y + 1) (by norm_num) (by norm_num; omega)).2.mp ((all_append _ _ _).mp ((ev_andPre h0 _ (ls y hy)).2.mp e2)).1
    omega
  · obtain ⟨x, hx, rfl⟩ : ∃ x, x < 2 ∧ textVH x = v := by
      rw [textHead_eq] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem_tab hp
    exact gate_and h0 _ (lits_append (lits_row h0 he 3 1 x (by norm_num) (by norm_num; omega)).1 (lits_row h0 he 2 1 (c / 32) (by norm_num) (by norm_num; omega)).1)

end

/-- a part from the fifth to the seventeenth at a resting position -/
theorem Resting.crisp5 {E : M.Env} {s : M.State} {σ : Vals} {S : States} {n : ℕ} {far : Bool} (I : Resting E s σ S n far) (hop : M.opOf (E.rom s.pc) ∈ runOps) {l : ℕ} (h1 : l ≠ 1) (h3 : l ≠ 3) (h19 : l ≠ 19) :
    ∀ h ∈ headsOf l, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  have K := I.looks hop
  intro h hh
  unfold headsOf at hh
  split at hh
  · exact absurd rfl h1
  · exact absurd rfl h3
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show h ∈ tab 16 (fun h => romHead h fun b => 2918 + b) from hh); exact K.rom i (by omega) _
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show h ∈ tab 16 (fun h => romHead (16 + h) fun b => 562 + b) from hh); exact K.rom (16 + i) (by omega) _
  · have z : ev (σ n) regGate = 0 := I.calm0 (by decide)
    rcases List.mem_append.mp (show h ∈ [fileHead rs1Id (fun i => 761 + i), fileHead rs2Id (fun i => 793 + i), fileHead rdId (fun i => 825 + i)] ++ tab 4 quoHead from hh) with hh | hh
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · obtain ⟨a, ha⟩ := K.rs1; exact K.file ha z
      · obtain ⟨a, ha⟩ := K.rs2; exact K.file ha z
      · obtain ⟨a, ha⟩ := K.rd; exact K.file ha z
    · obtain ⟨i, hi, rfl⟩ := mem_tab hh; exact K.quo i hi (I.calm0 (by decide))
  · rcases List.mem_append.mp (show h ∈ tab 4 (digHead 1) ++ tab 4 (digHead 2) from hh) with hh | hh <;> obtain ⟨i, hi, rfl⟩ := mem_tab hh
    · exact K.dig 1 i (Or.inl rfl) hi (I.calm0 (by decide))
    · exact K.dig 2 i (Or.inr rfl) hi (I.calm0 (by decide))
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show h ∈ tab 16 (fun h => ramHead h fun i => 2922 + i) from hh); exact K.ram i (by omega) _ (I.calm0 (by decide)) (I.calm0 (by decide))
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show h ∈ tab 16 (fun h => ramHead (16 + h) fun i => 2689 + i) from hh); exact K.ram (16 + i) (by omega) _ (I.calm0 (by decide)) (I.calm0 (by decide))
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show h ∈ tab 16 dromHead from hh); exact K.drom i hi
  · exact absurd rfl h19
  · simp at hh

/-! ### the heads of the parts 1, 3 and 19 -/

/-- What a halving counter of the circuit needs at a position: reset and step are marks, never both, and it reads 0 or a power of one half with at most 80 halvings. -/
structure Halves (σ : Val) (reset stp : Form) (dest : ℕ) : Prop where
  reset01 : Bool01 σ reset
  step01 : ev σ reset = 0 → Bool01 σ stp
  apart0 : ev σ reset = 1 → ev σ stp = 0
  size : σ dest = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ dest = 1 / 2 ^ k

/-- the four counters -/
structure FourCounters (σ : Val) : Prop where
  c302 : Halves σ isJR commitStep 302
  c303 : Halves σ recStart (neg recStart ++ smul (-1) isText) 303
  c304 : Halves σ vReset (neg vReset ++ smul (-1) isText) 304
  c440 : Halves σ isTCO (dim capwId) 440

section
variable {txt : ℕ → ℕ} {σ : Vals} {S : States} {n q : ℕ} (H : TextAt txt σ S n q)
include H

/-- part 1 at a token of the text -/
theorem TextAt.crisp1 : ∀ h ∈ heads1, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  have h0 := H.one
  have z1 : ev (σ n) isJR = 0 := H.low isJR (by decide)
  have z2 : ev (σ n) recStart = 0 := H.low recStart (by decide)
  have z3 : ev (σ n) vReset = 0 := H.low vReset (by decide)
  have zc : ev (σ n) commitStep = 0 := H.low commitStep (by decide)
  have zg : ev (σ n) (isGO ++ isHALT) = 0 := H.low (isGO ++ isHALT) (by decide)
  have tx : ev (σ n) isText = 1 := by rw [H.isTxt]; simp [B]
  have w2 : ev (σ n) (neg recStart ++ smul (-1) isText) = 0 := by rw [ev_wait h0, z2, tx]; norm_num
  have w3 : ev (σ n) (neg vReset ++ smul (-1) isText) = 0 := by rw [ev_wait h0, z3, tx]; norm_num
  intro h hh
  unfold heads1 at hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · exact crisp_reg h0 (by rw [z1]; exact Lit.zero) fun hg => by rw [z1] at hg; norm_num at hg
  · exact crisp_cnt h0 (Or.inl z1) (fun _ => Or.inl zc) fun h => by rw [z1] at h; norm_num at h
  · exact crisp_cnt h0 (Or.inl z2) (fun _ => Or.inl w2) fun h => by rw [z2] at h; norm_num at h
  · exact crisp_cnt h0 (Or.inl z3) (fun _ => Or.inl w3) fun h => by rw [z3] at h; norm_num at h
  · exact crisp_reg h0 (by rw [zg]; exact Lit.zero) fun hg => by rw [zg] at hg; norm_num at hg
  · refine crisp_reg h0 ?_ fun _ i _ => by rw [H.opens]; exact lit_B _
    rw [ev_append, H.opens, H.closes]
    by_cases e : q = qOpen
    · rw [B_true e, B_false (by rw [e]; decide)]; exact ⟨1, by norm_num, le_rfl⟩
    · rw [B_false e, zero_add]; exact lit_B _

/-- part 3 -/
theorem TextAt.crisp3 {b : Bool} (hb : ev (σ n) armed = B (b = true)) : ∀ h ∈ heads3, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  intro h hh
  rw [List.mem_singleton.mp (show h ∈ [counterHead isTCO (dim capwId) 440] from hh)]
  exact crisp_cnt H.one (bool_of_B H.opens) (fun _ => bool_of_B (by rw [ev_dim]; exact H.caught hb)) fun h => by
    have e : q = qOpen := B_eq_one.mp (H.opens ▸ h)
    rw [ev_dim, H.caught hb]; exact B_false fun x => x.2 e

/-- part 19: the text buffer takes the first 16 bytes of a caught token -/
theorem TextAt.crisp19 (R : Reading σ S n) (K : Looks (σ n)) {b : Bool} {k : ℕ} (hb : ev (σ n) armed = B (b = true)) (hk : q ≠ qOpen → b = true → CapIs (S 3 0 0 (n - 1)) k) :
    ReadCrisp σ n textHead ∧ WriteCrisp σ n textHead := by
  have h0 := H.one
  have w := H.caught hb
  have vh : ∀ v ∈ textHead.vh, ∃ x, x < 2 ∧ v = textVH x := fun v hv => by
    rw [textHead_eq] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩
  have opened : ∀ v ∈ textHead.vh, 0 < ev (σ n) v.b → b = true ∧ q ≠ qOpen := fun v hv ho => by
    obtain ⟨x, _, rfl⟩ := vh v hv
    have ho : 0 < ev (σ n) (gateB (dim capwId)) := ho
    by_contra hc
    rw [ev_gateB h0, ev_dim, w, B_false hc] at ho; norm_num at ho
  refine ⟨K.textRead, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv ho => ?_, fun v hv ho c hc => ?_⟩⟩
  · obtain ⟨x, _, rfl⟩ := vh v hv
    exact sharp_gateB h0 (show Lit (ev (σ n) (dim capwId)) by rw [ev_dim, w]; exact lit_B _)
  · obtain ⟨x, _, rfl⟩ := vh v hv
    show ev (σ n) (smul 238 isTCO) = 0 ∨ ev (σ n) (smul 238 isTCO) = 110 ∨ ev (σ n) (smul 238 isTCO) = 238
    rw [ev_smul, H.opens]
    by_cases e : q = qOpen
    · right; right; rw [B_true e]; norm_num
    · left; rw [B_false e]; norm_num
  · obtain ⟨hb', e⟩ := opened v hv ho
    refine ⟨fun c hc => ?_, by rw [H.capAt R hb e hb' (hk e hb')]; simp⟩
    obtain ⟨i, hi, rfl⟩ := mem_tab (show c ∈ tab 80 fun i => pick (i + 1) (capRow (i + 1)) from hc)
    have z : ev (σ n) isTCO = 0 := by rw [H.opens, B_false e]
    have c1 : ∀ c, S 3 0 0 n 1 c = if c < 2 then 16777216 else 0 := by
      intro c; rw [H.state 3 0 0 _ rfl _ rfl]; exact cnt_still_row h0 z _ c
    rw [chv_pick h0, capRow_val (H.capMarks R e (H.capNext hb e hb' (hk e hb')) c1) i hi]
    exact sharp_lit (lit_B _)
  · obtain ⟨x, hx, rfl⟩ := vh v hv
    rcases List.mem_append.mp (show c ∈ refCh (cst 1) ++ tab 64 (fun c => bitCh (2 + c) (dim (158 + 8 * (8 * x + c / 8) + c % 8))) from hc) with hc | hc
    · obtain ⟨a, b⟩ := ref_vals (Or.inr (by rw [ev_cst _ h0]; norm_num)) c hc
      exact ⟨fun _ => b, fun h => absurd a (by omega)⟩
    · obtain ⟨i, hi, rfl⟩ := mem_tab hc
      refine ⟨fun h => absurd h (by show ¬2 + i < 2; omega), fun _ => ?_⟩
      obtain ⟨z, hz, z1⟩ := lit_B ((txt q).testBit (64 * x + i) = true)
      refine ⟨z, ?_, z1⟩
      unfold bitCh
      rw [chv_now, ev_smul, show 158 + 8 * (8 * x + i / 8) + i % 8 = 158 + (64 * x + i) by omega, H.byteBit (64 * x + i) (by omega), hz]; push_cast; ring

/-- **At a token of the text every head is sharp.** -/
theorem TextAt.crisp_all (R : Reading σ S n) {E : M.Env} {s : M.State} {far : Bool} (I : Resting E s σ S n far) (hop : M.opOf (E.rom s.pc) ∈ runOps) {b : Bool} {k : ℕ} (hb : ev (σ n) armed = B (b = true))
    (hk : q ≠ qOpen → b = true → CapIs (S 3 0 0 (n - 1)) k) (l : ℕ) : ∀ h ∈ headsOf l, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  by_cases h1 : l = 1
  · subst h1; exact H.crisp1
  by_cases h3 : l = 3
  · subst h3; exact H.crisp3 hb
  by_cases h19 : l = 19
  · subst h19
    intro h hh
    rw [List.mem_singleton.mp (show h ∈ [textHead] from hh)]
    exact H.crisp19 R (I.looks hop) hb hk
  exact I.crisp5 hop h1 h3 h19

/-- the four counters at a token of the text: the first three stand still, the one of caught tokens counts while a call is open -/
theorem TextAt.counters (R : Reading σ S n) {E : M.Env} {s : M.State} {far : Bool} (I : Resting E s σ S n far) (Z : Zeroed far S (n - 1)) {b : Bool} (hb : ev (σ n) armed = B (b = true)) : FourCounters (σ n) := by
  have h0 := H.one
  have z1 : ev (σ n) isJR = 0 := H.low isJR (by decide)
  have z2 : ev (σ n) recStart = 0 := H.low recStart (by decide)
  have z3 : ev (σ n) vReset = 0 := H.low vReset (by decide)
  have tx : ev (σ n) isText = 1 := by rw [H.isTxt]; simp [B]
  have w2 : ev (σ n) (neg recStart ++ smul (-1) isText) = 0 := by rw [ev_wait h0, z2, tx]; norm_num
  have w3 : ev (σ n) (neg vReset ++ smul (-1) isText) = 0 := by rw [ev_wait h0, z3, tx]; norm_num
  obtain ⟨_, p2, p3, _⟩ := part1_vals σ n (fun j x => S 1 j x n)
  have m2 := R.made 1 303 (Or.inl ⟨by norm_num, by norm_num⟩)
  have m3 := R.made 1 304 (Or.inl ⟨by norm_num, by norm_num⟩)
  rw [show headsOf 1 = heads1 from rfl] at m2 m3
  obtain ⟨_, v2⟩ := still_read h0 z2 w2 (H.state 1 2 0 _ rfl _ rfl) (Z 2 (Or.inl rfl))
  obtain ⟨_, v3⟩ := still_read h0 z3 w3 (H.state 1 3 0 _ rfl _ rfl) (Z 3 (Or.inr rfl))
  have one : ∀ {v : ℚ}, v = (if far = true then 0 else 1) → v = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ v = 1 / 2 ^ k := fun h => by
    cases far
    · exact Or.inr ⟨0, by norm_num, by rw [h]; norm_num⟩
    · exact Or.inl (by rw [h]; simp)
  refine ⟨⟨Or.inl z1, fun _ => Or.inl (H.low commitStep (by decide)), fun h => by rw [z1] at h; norm_num at h, Or.inr ⟨s.n, by have := I.count; omega, by rw [I.cnt, one_div_pow]⟩⟩,
    ⟨Or.inl z2, fun _ => Or.inl w2, fun h => by rw [z2] at h; norm_num at h, one (m2.trans (p2.trans v2))⟩, ⟨Or.inl z3, fun _ => Or.inl w3, fun h => by rw [z3] at h; norm_num at h, one (m3.trans (p3.trans v3))⟩,
    ⟨bool_of_B H.opens, fun _ => bool_of_B (by rw [ev_dim]; exact H.caught hb), fun h => by
      have e : q = qOpen := B_eq_one.mp (H.opens ▸ h)
      rw [ev_dim, H.caught hb]; exact B_false fun x => x.2 e, ?_⟩⟩
  -- the count of caught tokens, as it is read
  have out : σ n 440 = vhOut σ n [pick 0 (neg isTCO), pick 1 (neg isTCO)] (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) 440 := by
    rw [R.made 3 440 rfl, show headsOf 3 = heads3 from rfl]; simp only [partOut, heads3, numbered, List.sum_cons, List.sum_nil, add_zero, hd_cnt]
  by_cases e : q = qOpen
  · left; rw [out, cnt_read0 _ h0 (by rw [H.opens, B_true e])]
  have t0 : ev (σ n) isTCO = 0 := by rw [H.opens, B_false e]
  have c1 : ∀ c, S 3 0 0 n 1 c = if c < 2 then 16777216 else 0 := fun c => by rw [H.state 3 0 0 _ rfl _ rfl]; exact cnt_still_row h0 t0 _ c
  have cap := I.loaded.cap
  simp only [shiftS_two] at cap
  rcases cap with z | ⟨k, k80, z⟩
  · left
    rw [out, vhOut_tab σ n 1 _ (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) (fun _ => cst 128) (fun _ => 440) rfl rfl 440, cnt_query h0 (Or.inl t0), ite_eq_right (c := ev (σ n) isTCO = 1) (by rw [t0]; norm_num)]
    simp only [Finset.sum_range_one, ite_true, ev_cst _ h0]
    rw [readCol_two (S 3 0 0 n) 0 1 2 16777216 (by norm_num) (by rw [z, c1]; norm_num), z, c1]; norm_num
  · right
    refine ⟨k, k80, ?_⟩
    rw [out, cnt_read (k := k) h0 z (fun _ => c1) (Or.inl t0), ite_eq_right (by rw [t0]; norm_num), one_div_pow]

end

/-! ### the token that prints a character, and the end mark -/

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {n : ℕ} (hn : 3 ≤ n)
include T L hn

/-- **At the last token of a stretch every head is sharp.** -/
theorem last_crisp {s : M.State} {far : Bool} (I : Resting E s σ S n far) (hop : M.opOf (E.rom s.pc) ∈ runOps) (l : ℕ) : ∀ h ∈ headsOf l, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  have h0 := T.one hn
  have w : σ n capwId = 0 := Chip.capw0 T L hn
  by_cases h1 : l = 1
  · subst h1; exact Chip.crisp1 T hn
  by_cases h3 : l = 3
  · subst h3
    intro h hh
    rw [List.mem_singleton.mp (show h ∈ [counterHead isTCO (dim capwId) 440] from hh)]
    exact crisp_cnt h0 (Or.inl (T.tco0 hn)) (fun _ => Or.inl (by rw [ev_dim]; exact w)) fun h => by rw [T.tco0 hn] at h; norm_num at h
  by_cases h19 : l = 19
  · subst h19
    intro h hh
    rw [List.mem_singleton.mp (show h ∈ [textHead] from hh)]
    refine ⟨(I.looks hop).textRead, write_shut (fun v hv => ⟨0, ?_, le_rfl⟩) fun v hv => ?_⟩
    · obtain ⟨x, _, rfl⟩ := mem_tab hv
      show ev (σ n) (gateB (dim capwId)) = _; rw [ev_gateB h0, ev_dim, w]; norm_num
    · obtain ⟨x, _, rfl⟩ := mem_tab hv
      left; show ev (σ n) (smul 238 isTCO) = 0; rw [ev_smul, T.tco0 hn]; ring
  exact I.crisp5 hop h1 h3 h19

end

end Chip
