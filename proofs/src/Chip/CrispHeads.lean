/-
Chip.CrispHeads: all 103 key heads, family by family: at every position of a run their queries, keys, gates and written numbers are sharp.
-/
import Chip.Crisp

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### one-row tables and counters -/

theorem crisp_reg {σ : Vals} {n m : ℕ} {f : ℕ → Form} {g : Form} {dest : ℕ → ℕ} (h0 : σ n 0 = 1) (hg : Lit (ev (σ n) g))
    (hf : ev (σ n) g = 1 → ∀ i, i < m → ∃ z : ℤ, ev (σ n) (f i) = z ∧ z ≤ 1) : ReadCrisp σ n (regHead m f g dest) ∧ WriteCrisp σ n (regHead m f g dest) := by
  have key : ∀ c ∈ [pick 0 (cst 1)], Sharp (chv σ n c) := by
    intro c hc; rw [List.mem_singleton.mp hc, chv_pick h0, ev_cst _ h0]; left; norm_num
  have one : (rowsOn σ n [pick 0 (cst 1)]).length ≤ 1 := by rw [row0_on h0]; simp
  have vh : ∀ v ∈ (regHead m f g dest).vh, v = regVH m f g dest := fun v hv => List.mem_singleton.mp hv
  refine ⟨⟨key, by exact le_trans one (by norm_num), fun v hv p hp => ?_⟩, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv _ => ⟨key, one⟩, fun v hv ho c hc => ?_⟩⟩
  · rw [vh v hv] at hp
    obtain ⟨i, _, rfl⟩ := mem_tab hp
    exact gate_one h0
  · rw [vh v hv]; exact sharp_gateB h0 hg
  · rw [vh v hv]; left; exact ev_nil _
  · rw [vh v hv] at hc ho
    have g1 : ev (σ n) g = 1 := (gate_open h0 hg).mp ho
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a, b⟩ := ref_vals (Or.inr (by rw [ev_cst _ h0]; norm_num)) c hc
      exact ⟨fun _ => b, fun h => absurd a (by omega)⟩
    · obtain ⟨i, hi, rfl⟩ := mem_tab hc
      refine ⟨fun h => absurd h (by show ¬2 + i < 2; omega), fun _ => ?_⟩
      obtain ⟨z, hz, z1⟩ := hf g1 i hi
      exact ⟨z, by unfold bitCh; rw [chv_now, ev_smul, hz]; push_cast; ring, z1⟩

theorem crisp_cnt {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (h0 : σ n 0 = 1) (hr : Bool01 (σ n) reset) (hs0 : ev (σ n) reset = 0 → Bool01 (σ n) stp)
    (hs1 : ev (σ n) reset = 1 → ev (σ n) stp = 0) : ReadCrisp σ n (counterHead reset stp dest) ∧ WriteCrisp σ n (counterHead reset stp dest) := by
  have nr : ev (σ n) (neg reset) = 1 - ev (σ n) reset := ev_neg _ h0 _
  have ln : Lit (ev (σ n) (neg reset)) := by
    rw [nr]; rcases hr with h | h <;> rw [h]
    · exact ⟨1, by norm_num, le_rfl⟩
    · exact ⟨0, by norm_num, by norm_num⟩
  have lr : Lit (ev (σ n) reset) := by
    rcases hr with h | h <;> rw [h]
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, le_rfl⟩
  have vh : ∀ v ∈ (counterHead reset stp dest).vh, v = cntVH reset stp dest := fun v hv => List.mem_singleton.mp hv
  refine ⟨⟨fun c hc => ?_, ?_, fun v hv p hp => ?_⟩, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv _ => ⟨fun c hc => ?_, ?_⟩, fun v hv _ c hc => ?_⟩⟩
  · have hc : c ∈ [pick 0 (neg reset), pick 1 (neg reset)] := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rw [chv_pick h0] <;> exact sharp_lit ln
  · show (rowsOn σ n [pick 0 (neg reset), pick 1 (neg reset)]).length ≤ 2
    unfold rowsOn; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  · rw [vh v hv] at hp
    rw [List.mem_singleton.mp (show p ∈ [((2 : ℕ), cst 128)] from hp)]; exact gate_one h0
  · rw [vh v hv]; exact sharp_always h0
  · rw [vh v hv]
    show ev (σ n) (smul 110 stp ++ smul 238 reset) = 0 ∨ ev (σ n) (smul 110 stp ++ smul 238 reset) = 110 ∨ ev (σ n) (smul 110 stp ++ smul 238 reset) = 238
    rw [ev_append, ev_smul, ev_smul]
    rcases hr with h | h
    · rcases hs0 h with h' | h' <;> rw [h, h'] <;> norm_num
    · rw [h, hs1 h]; norm_num
  · have hc : c ∈ [pick 0 reset, pick 1 (neg reset)] := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rw [chv_pick h0]
    · exact sharp_lit lr
    · exact sharp_lit ln
  · show (rowsOn σ n [pick 0 reset, pick 1 (neg reset)]).length ≤ 1
    rw [cnt_keys h0 hr]; split_ifs <;> simp
  · rw [vh v hv] at hc
    rcases List.mem_append.mp (show c ∈ refCh (neg reset) ++ [bitCh 2 reset] from hc) with hc | hc
    · obtain ⟨a, b⟩ := ref_vals (by rw [nr]; rcases hr with h | h <;> rw [h] <;> norm_num) c hc
      exact ⟨fun _ => b, fun h => absurd a (by omega)⟩
    · rw [List.mem_singleton.mp hc]
      refine ⟨fun h => absurd h (by show ¬2 < 2; omega), fun _ => ?_⟩
      obtain ⟨z, hz, z1⟩ := lr
      exact ⟨z, by unfold bitCh; rw [chv_now, ev_smul, hz]; push_cast; ring, z1⟩

/-! ### facts of a site -/

section
variable {σ : Val}

theorem runOps_crisp : ∀ u ∈ runOps, u < 59 ∧ uCode u = u ∧ u ≠ uBLD ∧ u ≠ uBSCAN ∧ u ∉ [uBMAC, uBMSB, uBLD, uBGET, uBPRD] := by decide

theorem Core.mark1 {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k) : Mark σ (M.opOf w) :=
  mark_word C.one C.e8 C.rom (runOps_crisp _ C.op).1 (runOps_crisp _ C.op).2.1.symm

/-- the address bits are bits at every position of a run -/
theorem Core.address {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k) : ∃ r, r < 2 ^ 32 ∧ Bits σ EA 32 r := by
  have m : ∀ x, x % 2 ^ 32 < 2 ^ 32 := fun x => Nat.mod_lt _ (by norm_num)
  have hm := C.mark1
  have hI := imm_word C.one C.e8 C.rom
  obtain ⟨r, h1, h2⟩ : ∃ r, r < 2 ^ 32 ∧ Bits σ rf 32 r := by
    by_cases a1 : M.opOf w = uADD
    · rw [a1] at hm; exact ⟨_, m _, (adder_uADD C.one C.e10 C.e12 a.isLt b.isLt C.regA C.regB hI hm).1⟩
    by_cases a2 : M.opOf w ∈ opsADDI
    · exact ⟨_, m _, (adder_opsADDI C.one C.e10 C.e12 a.isLt (M.immOf w).isLt C.regA C.regB hI hm a2).1⟩
    by_cases a3 : M.opOf w ∈ opsSUB
    · exact ⟨_, m _, (adder_opsSUB C.one C.e10 C.e12 a.isLt b.isLt C.regA C.regB hI hm a3).1⟩
    by_cases a4 : M.opOf w ∈ opsSUBI
    · exact ⟨_, m _, (adder_opsSUBI C.one C.e10 C.e12 a.isLt (M.immOf w).isLt C.regA C.regB hI hm a4).1⟩
    · exact ⟨0, by norm_num, (adder_others C.one C.e10 C.e12 C.regA C.regB hI hm (by
        simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨a1, ⟨a2, a3⟩, a4⟩)).1⟩
  exact ⟨r, h1, ea_bits h2 (ea_others C.one C.e10 C.e12 C.regA C.jbin hm (runOps_crisp _ C.op).2.2.1 (runOps_crisp _ C.op).2.2.2.1)⟩

/-- no row of the digit file is chosen by an instruction of the claim -/
theorem Core.no_digit {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k) : ∀ r, r < 128 → σ (qrId r) = 0 := by
  obtain ⟨j, hj⟩ := C.place
  have eJ : ev σ jInt = ((min j 66 : ℕ) : ℚ) := ev_marks jtId j 66 hj
  exact qr_zero C.one C.e10 C.mark1 C.regB (spare_bits C.one C.e8 C.rom) (slot_bits C.one C.e8 C.rom 3 (by norm_num) (by norm_num)).bool' eJ (Nat.min_le_right _ _)
    (runOps_crisp _ C.op).2.2.2.2

/-- the marks of the digits that were said so far -/
theorem Front.nd (h0 : σ 0 = 1) (F : Front σ) : ∀ d, 1 ≤ d → d ≤ 8 → Bool01 σ (dim (ndId d)) := by
  obtain ⟨j, _, hj⟩ := F.j
  obtain ⟨v, _, hv⟩ := F.v
  intro d h1 h2
  exact bool_of_B (by
    rw [ev_dim]
    exact nd_val h0 F.e4 (jInt_val h0 F.e2 hj.count) (Nat.min_le_right _ _) (vInt_val h0 F.e2 hv.count) (Nat.min_le_right _ _) d h1 h2)

/-- the bits of the return address -/
theorem Site.link (hS : Site σ) : ∀ i, 2 ≤ i → i < 20 → Bool01 σ (dim (linkId i)) := by
  obtain ⟨F, w, a, b, d, q, k, C⟩ := hS
  obtain ⟨x, hx, hA⟩ := F.anchor
  obtain ⟨n, hn, hN⟩ := F.n
  intro i h1 h2
  have e : ev σ nInt = (n : ℚ) := by rw [nInt_val C.one F.e2 hN.count, Nat.min_eq_left hn]
  have hW := w1_bits C.one hA (by simpa using hx) e hn F.e4
  exact bool_of_B (by rw [ev_dim]; exact link_val C.one C.e8 C.rom (fun k _ => byte_le _ k) hW (by omega) i h1 h2)

end

/-! ### every head -/

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n) (hS : ∀ m, 3 ≤ m → m ≤ n → Site (σ m))
include T hn hS

omit hS in
theorem crisp1 : ∀ h ∈ heads1, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  have h0 := T.one hn
  have ejr := T.jr hn
  have ecm := T.commit hn
  have ers := T.recStart hn
  have evr := T.vReset hn
  have etx := T.text0 hn
  have ego : ev (σ n) isGO = B ((tok n).fam = 18) := T.fam hn 18 (by norm_num)
  have eha : ev (σ n) isHALT = B ((tok n).fam = 17) := T.fam hn 17 (by norm_num)
  have b01 : ∀ {f : Form} {p : Prop} [Decidable p], ev (σ n) f = B p → Bool01 (σ n) f := fun h => bool_of_B h
  have place : ∀ {reset : Form} {p : Prop} [Decidable p], ev (σ n) reset = B p → ReadCrisp σ n (counterHead reset (neg reset ++ smul (-1) isText) 303) ∧
      WriteCrisp σ n (counterHead reset (neg reset ++ smul (-1) isText) 303) ∧ ReadCrisp σ n (counterHead reset (neg reset ++ smul (-1) isText) 304) ∧
      WriteCrisp σ n (counterHead reset (neg reset ++ smul (-1) isText) 304) := by
    intro reset p _ hr
    have e : ev (σ n) (neg reset ++ smul (-1) isText) = 1 - ev (σ n) reset := by rw [ev_append, ev_neg _ h0, ev_smul, etx]; ring
    have a := fun dest => crisp_cnt (dest := dest) h0 (b01 hr) (fun h => Or.inr (by rw [e, h]; norm_num)) (fun h => by rw [e, h]; norm_num)
    exact ⟨(a 303).1, (a 303).2, (a 304).1, (a 304).2⟩
  intro h hh
  unfold heads1 at hh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl
  · refine crisp_reg h0 (by rw [ejr]; exact lit_B _) fun hg i hi => ?_
    rw [T.jrPay hn (B_eq_one.mp (ejr ▸ hg)) i hi]; exact lit_B _
  · exact crisp_cnt h0 (b01 ejr) (fun _ => b01 ecm) fun h => by rw [ecm]; exact B_false fun x => x.2 (B_eq_one.mp (ejr ▸ h))
  · exact ⟨(place ers).1, (place ers).2.1⟩
  · exact ⟨(place evr).2.2.1, (place evr).2.2.2⟩
  · refine crisp_reg h0 ?_ fun _ i _ => by rw [ego]; exact lit_B _
    rw [ev_append, ego, eha]
    by_cases h1 : (tok n).fam = 18
    · rw [B_true h1, B_false (by omega)]; exact ⟨1, by norm_num, le_rfl⟩
    · rw [B_false h1, zero_add]; exact lit_B _
  · refine crisp_reg h0 ?_ fun _ i _ => by rw [T.tco0 hn]; exact Lit.zero
    rw [ev_append, T.tco0 hn, T.tcc0 hn]; exact ⟨0, by norm_num, by norm_num⟩

/-- the mark "this text token goes into the buffer" is 0 -/
theorem capw_zero : σ n capwId = 0 := by
  obtain ⟨F, _⟩ := hS n hn le_rfl
  have ea : ev (σ n) armed = B (ev (σ n) armed = 1) := by rcases F.armed with h | h <;> rw [h] <;> simp [B]
  rw [capw_val (T.one hn) F.e2 (t := False) (s := False) (by rw [T.text0 hn, B_false id]) ea (by rw [T.tco0 hn, B_false id])]
  exact B_false fun h => h.1

theorem crisp3 : ∀ h ∈ heads3, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  intro h hh
  rw [List.mem_singleton.mp (show h ∈ [counterHead isTCO (dim capwId) 440] from hh)]
  exact crisp_cnt (T.one hn) (Or.inl (T.tco0 hn)) (fun _ => Or.inl (by rw [ev_dim]; exact capw_zero T hn hS)) fun h => by rw [T.tco0 hn] at h; norm_num at h

omit T hn hS in
/-- a read-only table: at most two rows, and nothing is written -/
theorem crisp_tbl (h0 : σ n 0 = 1) {rw : ℕ → List Form} {sel : ℕ → ℕ → ℕ → List Form} {dest : ℕ → ℕ} {hit : Prop} [Decidable hit] {p : ℕ}
    (hrw : ∀ i, i < 64 → (∀ f ∈ rw i, Lit (ev (σ n) f)) ∧ (All (σ n) (rw i) ↔ hit ∧ i = p)) (hsel : ∀ a b x, a < 2 → b < 8 → x < 2 → ∀ f ∈ sel a b x, Lit (ev (σ n) f)) :
    ReadCrisp σ n (tableHead rw sel dest) ∧ WriteCrisp σ n (tableHead rw sel dest) := by
  have m : ∀ r : ℕ, r % 64 < 64 := fun r => Nat.mod_lt _ (by norm_num)
  have li : ∀ r, Lit (ev (σ n) (andPre (rw (r % 64)))) := fun r => (ev_andPre h0 _ (hrw _ (m r)).1).1
  have vh : ∀ v ∈ (tableHead rw sel dest).vh, ∃ x, x < 2 ∧ v = tblVH sel dest x := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := mem_tab (show v ∈ tab 2 (tblVH sel dest) from hv); exact ⟨x, hx, rfl⟩
  refine ⟨⟨fun c hc => ?_, ?_, fun v hv q hq => ?_⟩, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv _ => ⟨fun c hc => ?_, ?_⟩, fun v hv _ c hc => ?_⟩⟩
  · obtain ⟨r, _, rfl⟩ := mem_tab (show c ∈ tab 128 fun r => pick r (andPre (rw (r % 64))) from hc)
    rw [chv_pick h0]; exact sharp_lit (li r)
  · show (rowsOn σ n (tab 128 fun r => pick r (andPre (rw (r % 64))))).length ≤ 2
    rw [rowsOn_tab (fun r => pick r (andPre (rw (r % 64)))) id (fun r => ev (σ n) (andPre (rw (r % 64)))) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _) (fun r _ => li r),
      List.map_id]
    have sub : ∀ r ∈ (List.range 128).filter (fun r => decide (ev (σ n) (andPre (rw (r % 64))) = 1)), r = p ∨ r = p + 64 := by
      intro r hr
      obtain ⟨a, b⟩ := List.mem_filter.mp hr
      have a := List.mem_range.mp a
      have := ((hrw _ (m r)).2.mp ((ev_andPre h0 _ (hrw _ (m r)).1).2.mp (of_decide_eq_true b))).2
      omega
    have nd : ((List.range 128).filter (fun r => decide (ev (σ n) (andPre (rw (r % 64))) = 1))).Nodup := List.nodup_range.filter _
    have : ((List.range 128).filter (fun r => decide (ev (σ n) (andPre (rw (r % 64))) = 1))) ⊆ [p, p + 64] := fun r hr => by
      rcases sub r hr with h | h <;> simp [h]
    exact (List.Subperm.length_le (List.subperm_of_subset nd this)).trans (by simp)
  · obtain ⟨x, hx, rfl⟩ := vh v hv
    obtain ⟨c, hc, rfl⟩ := mem_tab hq
    exact gate_and h0 _ (hsel _ _ _ (by omega) (by omega) hx)
  · obtain ⟨x, _, rfl⟩ := vh v hv; exact sharp_always h0
  · obtain ⟨x, _, rfl⟩ := vh v hv; left; exact ev_nil _
  · exact absurd hc (by show c ∉ ([] : List Ch); simp)
  · show (rowsOn σ n []).length ≤ 1; simp [rowsOn]
  · obtain ⟨x, _, rfl⟩ := vh v hv; exact absurd hc (by show c ∉ ([] : List Ch); simp)

theorem crisp_rom (h : ℕ) (hh : h < 32) (dest : ℕ → ℕ) : ReadCrisp σ n (romHead h dest) ∧ WriteCrisp σ n (romHead h dest) := by
  obtain ⟨_, w, a, b, d, q, k, C⟩ := hS n hn le_rfl
  have h0 := C.one
  obtain ⟨x, _, hx⟩ := C.index
  have hx : Bits (σ n) wF 16 x := hx
  refine crisp_tbl h0 (hit := x / 2048 % 32 = h) (p := x / 16 % 64) (fun i hi => ?_) fun a b y ha hb hy => ?_
  · obtain ⟨a1, a2⟩ := lits_row h0 hx 4 6 i (by norm_num) (by norm_num; omega)
    obtain ⟨b1, b2⟩ := lits_row h0 hx 11 5 h (by norm_num) (by norm_num; omega)
    refine ⟨lits_append a1 b1, ?_⟩
    rw [all_append, a2, b2]; norm_num; constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩
  · exact lits_append (lits_append (lits_row h0 hx 3 1 a (by norm_num) (by norm_num; omega)).1 (lits_row h0 hx 0 3 b (by norm_num) (by norm_num; omega)).1)
      (lits_row h0 hx 10 1 y (by norm_num) (by norm_num; omega)).1

theorem crisp5 : ∀ h ∈ heads5, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  intro h hh; obtain ⟨i, hi, rfl⟩ := mem_tab hh; exact crisp_rom T hn hS i (by omega) _
theorem crisp7 : ∀ h ∈ heads7, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  intro h hh; obtain ⟨i, hi, rfl⟩ := mem_tab hh; exact crisp_rom T hn hS (16 + i) (by omega) _

theorem crisp17 : ∀ h ∈ heads17, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  intro h hh
  obtain ⟨i, hi, rfl⟩ := mem_tab hh
  obtain ⟨_, w, a, b, d, q, k, C⟩ := hS n hn le_rfl
  have h0 := C.one
  obtain ⟨e, _, he⟩ := C.address
  refine crisp_tbl h0 (hit := e / 8192 % 16 = i) (p := e / 64 % 64) (fun j hj => ?_) fun a b y ha hb hy => ?_
  · obtain ⟨a1, a2⟩ := lits_row h0 he 6 6 j (by norm_num) (by norm_num; omega)
    obtain ⟨b1, b2⟩ := lits_row h0 he 13 4 i (by norm_num) (by norm_num; omega)
    refine ⟨lits_append a1 b1, ?_⟩
    rw [all_append, a2, b2]; norm_num; constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩
  · exact lits_append (lits_append (lits_row h0 he 5 1 a (by norm_num) (by norm_num; omega)).1 (lits_row h0 he 2 3 b (by norm_num) (by norm_num; omega)).1)
      (lits_row h0 he 12 1 y (by norm_num) (by norm_num; omega)).1

/-- the sources of a register bit are whole multiples of 128, at most 128 -/
theorem src_chan (h4 : 4 ≤ n) (i : ℕ) (hi : i < 32) (c : ℕ) : ∀ s ∈ regSrc i, ∃ z : ℤ, chv σ n (bitCh c s.1 s.2) = 128 * z ∧ z ≤ 1 := by
  have two : ∀ (p q : Prop) [Decidable p] [Decidable q], ¬(p ∧ q) → ∃ z : ℤ, B p + B q = z ∧ z ≤ 1 := by
    intro p q _ _ h
    by_cases hp : p
    · exact ⟨1, by rw [B_true hp, B_false fun hq => h ⟨hp, hq⟩]; norm_num, le_rfl⟩
    · rw [B_false hp, zero_add]; exact lit_B _
  have now : ∀ f : Form, (∃ z : ℤ, ev (σ n) f = z ∧ z ≤ 1) → ∃ z : ℤ, chv σ n (bitCh c f [1, 0, 0, 0]) = 128 * z ∧ z ≤ 1 := by
    rintro f ⟨z, hz, h1⟩; exact ⟨z, by unfold bitCh; rw [chv_now, ev_smul, hz]; push_cast; ring, h1⟩
  intro s hs
  unfold regSrc at hs
  rcases List.mem_append.mp hs with hs | hs
  · by_cases h15 : i < 15
    · rw [show Nat.blt i 15 = true by simpa [Nat.blt_eq] using h15, Bool.cond_true] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact now _ (by rw [T.payF0 hn i h15]; exact lit_B _)
      · exact piece_chan T (Or.inl rfl) n i c h15 (Or.inl rfl)
      · exact piece_chan T (Or.inr (Or.inl rfl)) n i c h15 (Or.inr (Or.inl rfl))
    · rw [blt_no h15, Bool.cond_false] at hs
      by_cases h30 : i < 30
      · rw [show Nat.blt i 30 = true by simpa [Nat.blt_eq] using h30, Bool.cond_true] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · refine now _ ?_
          rw [ev_append, T.payF1 hn (i - 15) (by omega), T.payF0 hn 14 (by norm_num)]
          exact two _ _ fun h => by omega
        · exact piece_chan T (Or.inr (Or.inl rfl)) n (i - 15) c (by omega) (Or.inl rfl)
      · rw [blt_no h30, Bool.cond_false, List.mem_singleton] at hs
        subst hs
        refine now _ ?_
        rw [ev_append, ev_append, T.payF2 hn (i - 30) (by omega), T.payF1 hn 14 (by norm_num), T.payF0 hn 14 (by norm_num)]
        by_cases hf : (tok n).fam = 3
        · rw [B_false (p := (tok n).fam = 2 ∧ _) (fun h => by omega), B_false (p := (tok n).fam = 1 ∧ _) (fun h => by omega), add_zero, add_zero]; exact lit_B _
        · rw [B_false (p := (tok n).fam = 3 ∧ _) (fun h => hf h.1), zero_add]; exact two _ _ fun h => by omega
  · cases hb : (Nat.ble 2 i && Nat.blt i 20)
    · rw [hb, Bool.cond_false] at hs; simp at hs
    · rw [hb, Bool.cond_true, List.mem_singleton] at hs
      subst hs
      simp only [Bool.and_eq_true, Nat.ble_eq] at hb
      obtain ⟨z, hz, z1⟩ := (Site.link (hS (n - 1) (by omega) (by omega)) i hb.1 (blt_true' hb.2)).lit
      exact ⟨z, by unfold bitCh; rw [chv_last, ev_smul, hz]; push_cast; ring, z1⟩

theorem crisp_file {sel : ℕ → ℕ} {dest : ℕ → ℕ} {r1 : ℕ} (hsel : ∀ r, 1 ≤ r → r ≤ 31 → σ n (sel r) = B (r1 = r)) :
    ReadCrisp σ n (fileHead sel dest) ∧ WriteCrisp σ n (fileHead sel dest) := by
  have h0 := T.one hn
  have hg : ev (σ n) regGate = B ((tok n).fam ∈ [1, 2, 3, 4]) := regGate_val T hn
  have vh : ∀ v ∈ (fileHead sel dest).vh, v = fileVH dest := fun v hv => List.mem_singleton.mp hv
  have hz : (fileVH dest).z = tab rcN fun j => (2 + j, cst 128) := numbered_tab (fun c (_ : RCol) => (c, cst 128)) regCols rc0 2
  have hv' : (fileVH dest).v = refCh (cst 1) ++ tab rcN fun j => bitCh (2 + j) (rc j).2.1 (rc j).2.2 := by
    show refCh (cst 1) ++ numbered (fun c (s : RCol) => bitCh c s.2.1 s.2.2) 2 regCols = _
    rw [numbered_tab _ regCols rc0 2]; rfl
  have open4 : 0 < ev (σ n) (fileVH dest).b → 4 ≤ n := by
    intro ho
    by_contra h4
    obtain rfl : n = 3 := by omega
    have : (tok 3).fam = 18 := by rw [T.go]; rfl
    exact shut_gateB h0 (by rw [hg, B_false (by rw [this]; decide)]) ho
  refine ⟨⟨fun c hc => ?_, ?_, fun v hv p hp => ?_⟩, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv ho => ?_, fun v hv ho c hc => ?_⟩⟩
  · obtain ⟨r, hr, rfl⟩ := mem_tab (show c ∈ tab 31 fun r => pick (r + 1) (dim (sel (r + 1))) from hc)
    rw [chv_pick h0, ev_dim, hsel (r + 1) (by omega) (by omega)]; exact sharp_lit (lit_B _)
  · refine le_trans (rows_le_one (fun r => pick (r + 1) (dim (sel (r + 1)))) (fun r => r + 1) (fun r => ev (σ n) (dim (sel (r + 1)))) (fun _ _ => rfl)
      (fun r _ => chv_pick h0 _ _) (fun r hr => by rw [ev_dim, hsel (r + 1) (by omega) (by omega)]; exact lit_B _) fun i j hi hj h1 h2 => ?_) (by norm_num)
    rw [ev_dim, hsel _ (by omega) (by omega), B_eq_one] at h1 h2; omega
  · rw [vh v hv, hz] at hp; obtain ⟨i, _, rfl⟩ := mem_tab hp; exact gate_one h0
  · rw [vh v hv]; exact sharp_gateB h0 (by rw [hg]; exact lit_B _)
  · rw [vh v hv]; left; exact ev_nil _
  · rw [vh v hv] at ho
    have h4 := open4 ho
    obtain ⟨_, w, a, b, d, q, k, C⟩ := hS (n - 1) (by omega) (by omega)
    have h1 := C.one
    have val : ∀ r, r < 31 → ev (σ (n - 1)) (dim (rdId (r + 1)) ++ smul (-1) noWrite) = B (M.rdOf w = r + 1) - B (M.opOf w ∈ M.noWrites) := by
      intro r hr
      rw [ev_append, ev_smul, ev_dim, rd_word h1 C.e8 C.rom (r + 1) (by omega) (by omega), noWrite_val C.mark1]; push_cast; ring
    have li : ∀ r, r < 31 → Lit (ev (σ (n - 1)) (dim (rdId (r + 1)) ++ smul (-1) noWrite)) := by
      intro r hr
      rw [val r hr]
      by_cases x : M.rdOf w = r + 1 <;> by_cases y : M.opOf w ∈ M.noWrites
      · exact ⟨0, by rw [B_true x, B_true y]; norm_num, by norm_num⟩
      · exact ⟨1, by rw [B_true x, B_false y]; norm_num, le_rfl⟩
      · exact ⟨-1, by rw [B_false x, B_true y]; norm_num, by norm_num⟩
      · exact ⟨0, by rw [B_false x, B_false y]; norm_num, by norm_num⟩
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := mem_tab (show c ∈ tab 31 fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0] from hc)
      rw [chv_pick1 h1]; exact sharp_lit (li r hr)
    · refine rows_le_one (fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0]) (fun r => r + 1)
        (fun r => ev (σ (n - 1)) (dim (rdId (r + 1)) ++ smul (-1) noWrite)) (fun _ _ => rfl) (fun r _ => chv_pick1 h1 _ _) li fun i j hi hj e1 e2 => ?_
      have one : ∀ r, r < 31 → ev (σ (n - 1)) (dim (rdId (r + 1)) ++ smul (-1) noWrite) = 1 → M.rdOf w = r + 1 := by
        intro r hr e
        rw [val r hr] at e
        by_contra hne
        rw [B_false hne] at e
        have := B_nonneg (M.opOf w ∈ M.noWrites); linarith
      have := one i hi e1; have := one j hj e2; omega
  · rw [vh v hv] at ho hc
    have h4 := open4 ho
    rw [hv'] at hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨a, b⟩ := ref_vals (Or.inr (by rw [ev_cst _ h0]; norm_num)) c hc
      exact ⟨fun _ => b, fun h => absurd a (by omega)⟩
    · obtain ⟨j, hj, rfl⟩ := mem_tab hc
      refine ⟨fun h => absurd h (by show ¬2 + j < 2; omega), fun _ => ?_⟩
      have mem : rc j ∈ regCols := by
        unfold rc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
      obtain ⟨i, hi, hm⟩ := (mem_cat 32).1 mem
      obtain ⟨s, hs, e⟩ := List.mem_map.mp hm
      rw [← e]; exact src_chan T hn hS h4 i hi (2 + j) s hs

theorem crisp_quo (h : ℕ) (hh : h < 4) : ReadCrisp σ n (quoHead h) ∧ WriteCrisp σ n (quoHead h) := by
  obtain ⟨F, w, a, b, d, q, k, C⟩ := hS n hn le_rfl
  have h0 := C.one
  obtain ⟨j, hj⟩ := C.place
  have eq : ev (σ n) isQD = B ((tok n).fam = M.fQD) := T.fam hn 10 (by norm_num)
  have vh : ∀ v ∈ (quoHead h).vh, ∃ e, e < 8 ∧ v = quoVH e := fun v hv => by
    rw [quoHead_eq] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
  refine ⟨⟨fun c hc => ?_, ?_, fun v hv p hp => ?_⟩, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv _ => ⟨fun c hc => ?_, ?_⟩, fun v hv _ c hc => ?_⟩⟩
  · rw [List.mem_singleton.mp (show c ∈ [pick 0 (cst 1)] from hc), chv_pick h0, ev_cst _ h0]; left; norm_num
  · show (rowsOn σ n [pick 0 (cst 1)]).length ≤ 2; rw [row0_on h0]; simp
  · obtain ⟨e, he, rfl⟩ := vh v hv
    obtain ⟨c, hc, rfl⟩ := mem_tab hp
    obtain ⟨z, hz, z1⟩ := (F.nd h0 (e + 1 + c / 4) (by omega) (by omega)).lit
    exact ⟨z, by rw [ev_smul, hz]; push_cast; ring, z1⟩
  · obtain ⟨e, he, rfl⟩ := vh v hv
    refine sharp_gateB h0 (show Lit (ev (σ n) (isQD ++ jEq (e + 2) ++ cst (-1))) from ?_)
    rw [ev_append, ev_append, eq, ev_jEq h0 hj (by omega), ev_cst _ h0]
    by_cases x : (tok n).fam = M.fQD <;> by_cases y : j = e + 2
    · exact ⟨1, by rw [B_true x, B_true y]; norm_num, le_rfl⟩
    · exact ⟨0, by rw [B_true x, B_false y]; norm_num, by norm_num⟩
    · exact ⟨0, by rw [B_false x, B_true y]; norm_num, by norm_num⟩
    · exact ⟨-1, by rw [B_false x, B_false y]; norm_num, by norm_num⟩
  · obtain ⟨e, _, rfl⟩ := vh v hv; left; exact ev_nil _
  · rw [List.mem_singleton.mp (show c ∈ [pick 0 isQD] from hc), chv_pick h0, eq]; exact sharp_lit (lit_B _)
  · show (rowsOn σ n [pick 0 isQD]).length ≤ 1
    unfold rowsOn; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  · obtain ⟨e, he, rfl⟩ := vh v hv
    rcases List.mem_append.mp (show c ∈ refCh (cst 1) ++ tab (4 * (8 - e)) (fun c => bitCh (2 + c) (pQD (c % 4))) from hc) with hc | hc
    · obtain ⟨a, b⟩ := ref_vals (Or.inr (by rw [ev_cst _ h0]; norm_num)) c hc
      exact ⟨fun _ => b, fun h => absurd a (by omega)⟩
    · obtain ⟨i, hi, rfl⟩ := mem_tab hc
      refine ⟨fun h => absurd h (by show ¬2 + i < 2; omega), fun _ => ?_⟩
      obtain ⟨z, hz, z1⟩ := lit_B ((tok n).fam = M.fQD ∧ ((tok n).pay % 16).testBit (i % 4) = true)
      exact ⟨z, by unfold bitCh; rw [chv_now, ev_smul, T.payQD hn (i % 4) (Nat.mod_lt _ (by norm_num)), hz]; push_cast; ring, z1⟩

theorem crisp9 : ∀ h ∈ heads9, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  obtain ⟨F, w, a, b, d, q, k, C⟩ := hS n hn le_rfl
  intro h hh
  unfold heads9 at hh
  rcases List.mem_append.mp hh with hh | hh
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl
    · exact crisp_file T hn hS (rs1_word C.one C.e8 C.rom)
    · exact crisp_file T hn hS (rs2_word C.one C.e8 C.rom)
    · exact crisp_file T hn hS (rd_word C.one C.e8 C.rom)
  · obtain ⟨i, hi, rfl⟩ := mem_tab hh; exact crisp_quo T hn hS i hi

/-- the digit file: nothing is written, because no token of the claim is a digit of a digit operation -/
theorem crisp11 (h11 : (tok n).fam ≠ M.fBD) : ∀ h ∈ heads11, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  obtain ⟨F, w, a, b, d, q, k, C⟩ := hS n hn le_rfl
  have h0 := C.one
  obtain ⟨j, hj⟩ := C.place
  have qz := C.no_digit
  have eB : ev (σ n) isBD = 0 := by rw [show isBD = dim (11 + 1) from rfl, T.fam hn 11 (by norm_num)]; exact B_false h11
  have sb : ∀ r, r < 8 → ∃ z : ℤ, ev (σ n) (isBD ++ dim (seldId r) ++ cst (-1)) = z ∧ z ≤ 0 := by
    intro r hr
    obtain ⟨z, hz, z1⟩ := (seld_bool (E := ⟨fun _ => w, fun _ => 0, fun _ => 0⟩) (s := ⟨fun _ => 0, fun _ => 0, 0, 0⟩) T hn C.rom C.regB r hr).lit
    exact ⟨z - 1, by rw [ev_append, ev_append, eB, hz, ev_cst _ h0]; push_cast; ring, by omega⟩
  intro h hh
  have : ∃ port i, (port = 1 ∨ port = 2) ∧ i < 4 ∧ h = digHead port i := by
    unfold heads11 at hh
    rcases List.mem_append.mp hh with hh | hh <;> obtain ⟨i, hi, rfl⟩ := mem_tab hh
    · exact ⟨1, i, Or.inl rfl, hi, rfl⟩
    · exact ⟨2, i, Or.inr rfl, hi, rfl⟩
  obtain ⟨port, i, hp, hi, rfl⟩ := this
  have vh : ∀ v ∈ (digHead port i).vh, ∃ R, R < 8 ∧ v = digVH port R := fun v hv => by
    rw [digHead_eq] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨_, by omega, rfl⟩
    · exact ⟨_, by omega, rfl⟩
  have shut : ∀ v ∈ (digHead port i).vh, ¬0 < ev (σ n) v.b := by
    intro v hv
    obtain ⟨R, hR, rfl⟩ := vh v hv
    obtain ⟨z, hz, z0⟩ := sb R hR
    exact shut_gateB h0 (by rw [hz]; exact_mod_cast z0)
  refine ⟨⟨?_, ?_, fun v hv p hp' => ?_⟩, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv ho => absurd ho (shut v hv), fun v hv ho => absurd ho (shut v hv)⟩⟩
  · rcases hp with rfl | rfl
    · intro c hc
      obtain ⟨r, hr, rfl⟩ := mem_tab (show c ∈ tab 64 fun r => pick r (jEq r) from hc)
      rw [chv_pick h0, ev_jEq h0 hj (by omega)]; exact sharp_lit (lit_B _)
    · intro c hc
      obtain ⟨r, hr, rfl⟩ := mem_tab (show c ∈ tab 128 fun r => pick r (dim (qrId r)) from hc)
      rw [chv_pick h0, ev_dim, qz r hr]; exact sharp_lit Lit.zero
  · rcases hp with rfl | rfl
    · refine le_trans (rows_le_one (fun r => pick r (jEq r)) id (fun r => ev (σ n) (jEq r)) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
        (fun r hr => by rw [ev_jEq h0 hj (by omega)]; exact lit_B _) fun x y hx hy e1 e2 => ?_) (by norm_num)
      rw [ev_jEq h0 hj (by omega), B_eq_one] at e1 e2; omega
    · refine le_trans (rows_le_one (fun r => pick r (dim (qrId r))) id (fun r => ev (σ n) (dim (qrId r))) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
        (fun r hr => by rw [ev_dim, qz r hr]; exact Lit.zero) fun x y hx hy e1 e2 => ?_) (by norm_num)
      rw [ev_dim, qz x hx] at e1; norm_num at e1
  · obtain ⟨R, _, rfl⟩ := vh v hv
    obtain ⟨c, _, rfl⟩ := mem_tab hp'; exact gate_one h0
  · obtain ⟨R, hR, rfl⟩ := vh v hv
    obtain ⟨z, hz, z0⟩ := sb R hR
    exact sharp_gateB h0 (show Lit (ev (σ n) (isBD ++ dim (seldId R) ++ cst (-1))) from ⟨z, hz, by omega⟩)
  · obtain ⟨R, _, rfl⟩ := vh v hv; left; exact ev_nil _

theorem crisp_ram (h : ℕ) (hh : h < 32) (dest : ℕ → ℕ) : ReadCrisp σ n (ramHead h dest) ∧ WriteCrisp σ n (ramHead h dest) := by
  obtain ⟨F, w, a, b, d, q, k, C⟩ := hS n hn le_rfl
  have h0 := C.one
  obtain ⟨e, _, he⟩ := C.address
  have vh : ∀ v ∈ (ramHead h dest).vh, ∃ x, x < 2 ∧ v = ramVH dest x := fun v hv => by
    rw [ramHead_eq] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩
  have gt : ∀ x, x < 2 → ev (σ n) (bif Nat.beq x 0 then isST0 ++ isSS0 else isST1 ++ isSS1) = B ((tok n).fam ∈ if x = 0 then [13, 15] else [14, 16]) := by
    intro x hx
    interval_cases x
    · exact ramGate0_val T hn
    · exact ramGate1_val T hn
  have open4 : ∀ x, x < 2 → 0 < ev (σ n) (ramVH dest x).b → 4 ≤ n := by
    intro x hx ho
    by_contra h4
    obtain rfl : n = 3 := by omega
    have : (tok 3).fam = 18 := by rw [T.go]; rfl
    exact shut_gateB h0 (by rw [gt x hx, B_false (by rw [this]; interval_cases x <;> decide)]) ho
  refine ⟨⟨fun c hc => ?_, ?_, fun v hv p hp => ?_⟩, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv ho => ?_, fun v hv ho c hc => ?_⟩⟩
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
  · obtain ⟨x, hx, rfl⟩ := vh v hv; exact sharp_gateB h0 (by rw [gt x hx]; exact lit_B _)
  · obtain ⟨x, _, rfl⟩ := vh v hv; left; exact ev_nil _
  · obtain ⟨x, hx, rfl⟩ := vh v hv
    have h4 := open4 x hx ho
    obtain ⟨_, w', a', b', d', q', k', C'⟩ := hS (n - 1) (by omega) (by omega)
    have h1 := C'.one
    obtain ⟨e', _, he'⟩ := C'.address
    have ls : ∀ r, r < 128 → (∀ f ∈ ramSel h r ++ [storesF], Lit (ev (σ (n - 1)) f)) := fun r hr =>
      lits_append (sel_lits h1 he' hh hr).1 (by intro f hf; rw [List.mem_singleton.mp hf, stores_val C'.mark1]; exact lit_B _)
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := mem_tab (show c ∈ tab 128 fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0] from hc)
      rw [chv_pick1 h1]; exact sharp_lit (ev_andPre h1 _ (ls r hr)).1
    · refine rows_le_one (fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0]) id (fun r => ev (σ (n - 1)) (andPre (ramSel h r ++ [storesF]))) (fun _ _ => rfl)
        (fun r _ => chv_pick1 h1 _ _) (fun r hr => (ev_andPre h1 _ (ls r hr)).1) fun x y hx hy e1 e2 => ?_
      have a1 := ((sel_lits h1 he' hh hx).2.mp ((all_append _ _ _).mp ((ev_andPre h1 _ (ls x hx)).2.mp e1)).1).2
      have a2 := ((sel_lits h1 he' hh hy).2.mp ((all_append _ _ _).mp ((ev_andPre h1 _ (ls y hy)).2.mp e2)).1).2
      omega
  · obtain ⟨x, hx, rfl⟩ := vh v hv
    have h4 := open4 x hx ho
    obtain ⟨_, w', a', b', d', q', k', C'⟩ := hS (n - 1) (by omega) (by omega)
    rcases List.mem_append.mp (show c ∈ refCh (cst 1) ++ tab 32 (fun i => bitCh (2 + i) (dim (sdId i)) [0, 1, 0, 0]) ++
        tab 32 (fun i => bitCh (34 + i) (pieceF (isSS0 ++ isSS1) (wordPiece i).1) (wordPiece i).2) from hc) with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨a, b⟩ := ref_vals (Or.inr (by rw [ev_cst _ h0]; norm_num)) c hc
        exact ⟨fun _ => b, fun h => absurd a (by omega)⟩
      · obtain ⟨i, hi, rfl⟩ := mem_tab hc
        refine ⟨fun h => absurd h (by show ¬2 + i < 2; omega), fun _ => ?_⟩
        obtain ⟨z, hz, z1⟩ := lit_B (d'.toNat.testBit i = true ∧ ¬(tok (n - 1)).fam = 0)
        exact ⟨z, by unfold bitCh; rw [chv_last, ev_smul, ev_dim, sd_val C'.one C'.e10 C'.regC (T.fV (by omega)) i hi, hz]; push_cast; ring, z1⟩
    · obtain ⟨i, hi, rfl⟩ := mem_tab hc
      refine ⟨fun h => absurd h (by show ¬34 + i < 2; omega), fun _ => ?_⟩
      unfold wordPiece
      by_cases h15 : i < 15
      · rw [show Nat.blt i 15 = true by simpa [Nat.blt_eq] using h15, Bool.cond_true]
        exact piece_chan T (Or.inr (Or.inr rfl)) n i _ h15 (Or.inr (Or.inr rfl))
      · rw [blt_no h15, Bool.cond_false]
        by_cases h30 : i < 30
        · rw [show Nat.blt i 30 = true by simpa [Nat.blt_eq] using h30, Bool.cond_true]
          exact piece_chan T (Or.inr (Or.inr rfl)) n (i - 15) _ (by omega) (Or.inr (Or.inl rfl))
        · rw [blt_no h30, Bool.cond_false]
          exact piece_chan T (Or.inr (Or.inr rfl)) n (i - 30) _ (by omega) (Or.inl rfl)

theorem crisp13 : ∀ h ∈ heads13, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  intro h hh; obtain ⟨i, hi, rfl⟩ := mem_tab hh; exact crisp_ram T hn hS i (by omega) _
theorem crisp15 : ∀ h ∈ heads15, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  intro h hh; obtain ⟨i, hi, rfl⟩ := mem_tab hh; exact crisp_ram T hn hS (16 + i) (by omega) _

theorem crisp19 : ∀ h ∈ heads19, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  intro h hh
  rw [List.mem_singleton.mp (show h ∈ [textHead] from hh)]
  obtain ⟨F, w, a, b, d, q, k, C⟩ := hS n hn le_rfl
  have h0 := C.one
  obtain ⟨e, _, he⟩ := C.address
  have hz := capw_zero T hn hS
  have vh : ∀ v ∈ textHead.vh, ∃ x, x < 2 ∧ v = textVH x := fun v hv => by
    rw [textHead_eq] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩
  have shut : ∀ v ∈ textHead.vh, ¬0 < ev (σ n) v.b := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := vh v hv
    exact shut_gateB h0 (show ev (σ n) (dim capwId) ≤ 0 by rw [ev_dim, hz])
  have ts : ∀ f ∈ tsel, Lit (ev (σ n) f) := ((Says.nots h0 he 11 4 (by norm_num)).cons (he 15 (by norm_num))).lit
  have ls : ∀ i, i < 80 → ∀ f ∈ litsOf (row EA 4 7) (i + 1) ++ tsel, Lit (ev (σ n) f) := fun i hi =>
    lits_append (lits_row h0 he 4 7 (i + 1) (by norm_num) (by norm_num; omega)).1 ts
  refine ⟨⟨fun c hc => ?_, ?_, fun v hv p hp => ?_⟩, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv ho => absurd ho (shut v hv), fun v hv ho => absurd ho (shut v hv)⟩⟩
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show c ∈ textQ from hc)
    rw [chv_pick h0]; exact sharp_lit (ev_andPre h0 _ (ls i hi)).1
  · refine le_trans (rows_le_one (fun i => pick (i + 1) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel))) (fun i => i + 1)
      (fun i => ev (σ n) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel))) (fun _ _ => rfl) (fun i _ => chv_pick h0 _ _) (fun i hi => (ev_andPre h0 _ (ls i hi)).1)
      fun x y hx hy e1 e2 => ?_) (by norm_num)
    have a1 := (lits_row h0 he 4 7 (x + 1) (by norm_num) (by norm_num; omega)).2.mp ((all_append _ _ _).mp ((ev_andPre h0 _ (ls x hx)).2.mp e1)).1
    have a2 := (lits_row h0 he 4 7 (y + 1) (by norm_num) (by norm_num; omega)).2.mp ((all_append _ _ _).mp ((ev_andPre h0 _ (ls y hy)).2.mp e2)).1
    omega
  · obtain ⟨x, hx, rfl⟩ := vh v hv
    obtain ⟨c, hc, rfl⟩ := mem_tab hp
    exact gate_and h0 _ (lits_append (lits_row h0 he 3 1 x (by norm_num) (by norm_num; omega)).1 (lits_row h0 he 2 1 (c / 32) (by norm_num) (by norm_num; omega)).1)
  · obtain ⟨x, _, rfl⟩ := vh v hv
    exact sharp_gateB h0 (show Lit (ev (σ n) (dim capwId)) by rw [ev_dim, hz]; exact Lit.zero)
  · obtain ⟨x, _, rfl⟩ := vh v hv
    left; show ev (σ n) (smul 238 isTCO) = 0; rw [ev_smul, T.tco0 hn]; ring

/-- **At every position of a run every head is sharp**: so the short rules of `Net` are the layer's own exact arithmetic there. -/
theorem crisp_all (h11 : (tok n).fam ≠ M.fBD) : ∀ l, ∀ h ∈ headsOf l, ReadCrisp σ n h ∧ WriteCrisp σ n h := by
  intro l h hh
  unfold headsOf at hh
  split at hh
  · exact crisp1 T hn h hh
  · exact crisp3 T hn hS h hh
  · exact crisp5 T hn hS h hh
  · exact crisp7 T hn hS h hh
  · exact crisp9 T hn hS h hh
  · exact crisp11 T hn hS h11 h hh
  · exact crisp13 T hn hS h hh
  · exact crisp15 T hn hS h hh
  · exact crisp17 T hn hS h hh
  · exact crisp19 T hn hS h hh
  · simp at hh

end

end Chip
