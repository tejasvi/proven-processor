/-
Chip.Site: what holds at every position of a run at which the next token of a record is still to come, whatever the operation is: at the start token, and behind every
token of a record except the last one of the run.
-/
import Chip.Runs

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the values of the first seven parts -/

/-- a halving counter as it is read: `n` steps since the last reset, and 0 at the reset itself -/
def Counted (σ : Val) (x reset : Form) (n : ℕ) : Prop := (ev σ reset = 1 ∧ n = 0 ∧ ev σ x = 0) ∨ (ev σ reset = 0 ∧ ev σ x = (1 / 2 : ℚ) ^ n)

theorem Counted.count {σ : Val} {x reset : Form} {n : ℕ} (h : Counted σ x reset n) : Count σ x reset n := h.imp (fun h => ⟨h.1, h.2.1⟩) id

/-- the row of the counter of caught text tokens is empty or holds a power of one half, for at most 80 tokens (the buffer has 80 rows) -/
def CapRow (S : St) : Prop := (∀ c, S 0 c = 0) ∨ ∃ k, k ≤ 80 ∧ CntRow S k

/-- The values of the token, what the first attention part reads, and the half sums over the first half of the code memory and of the working memory. -/
structure Front (σ : Val) : Prop where
  tok : ∃ t : Tok, ∀ v, v < 286 → σ v = feat t v
  e2 : Eqns σ nodes2
  e4 : Eqns σ nodes4
  anchor : ∃ x, x < 65536 ∧ Bits σ anchorF 16 x
  n : ∃ n, n ≤ 63 ∧ Counted σ xn isJR n
  /-- the place in the record, or a place far behind a start token, as it is read before the first run of a conversation -/
  j : ∃ j, (j ≤ 15 ∨ j = 66) ∧ Counted σ xj recStart j
  v : ∃ v, v ≤ 80 ∧ Counted σ xv vReset v
  run : Bool01 σ running
  armed : Bool01 σ armed
  cap : σ 440 = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ 440 = (1 / 2) ^ k
  half5 : ∀ b, b < 4 → ∃ y : ℕ, y ≤ 255 ∧ σ (2918 + b) = (y : ℚ) / 256
  half13 : ∀ i, i < 32 → Bool01 σ (dim (2922 + i))

/-- What the parts from the eighth on read.  `w`: the instruction word; `a`, `b`, `d`: the registers of its three slots; `q`: what the quotient register shows; `k`: the
quotient digit that comes next (8 or more: none). -/
structure Core (σ : Val) (w a b d q : Word) (k : ℕ) : Prop where
  one : σ 0 = 1
  e8 : Eqns σ nodes8
  e10 : Eqns σ nodes10
  e12 : Eqns σ nodes12
  e14 : Eqns σ nodes14
  e16 : Eqns σ nodes16
  e18 : Eqns σ nodes18
  e20 : Eqns σ nodes20
  op : M.opOf w ∈ runOps
  rom : ∀ k, k < 4 → ev σ (romB k) = (M.byte w k : ℚ)
  own : σ ownerId = 1
  place : ∃ j, ∀ m, m < 66 → σ (jtId m) = B (m < j)
  jbin : ∀ i, i < 7 → Bool01 σ (dim (jbinId i))
  index : ∃ x, x < 65536 ∧ Bits σ (d1 wId) 16 x
  regA : Bits σ A 32 a.toNat
  regB : Bits σ Bf 32 b.toNat
  regC : Bits σ C 32 d.toNat
  quo : Bits σ Chip.quo 32 q.toNat
  digit : Digit σ k
  mem1 : ∀ i, i < 32 → Bool01 σ (Chip.mem i)
  data1 : ∀ k, k < 4 → ∃ y : ℕ, y ≤ 255 ∧ ev σ (dromB k) = y
  text1 : ∀ i, i < 32 → Bool01 σ (tmem i)
  dig : ∀ p r b, 1 ≤ p → p ≤ 2 → r < 8 → b < 4 → Bool01 σ (digF p r b)
  carry1 : ∀ i, 4 ≤ i → i < 8 → Bool01 σ (pBD i)

/-- what holds at every position of a run at which the next token of a record is still to come -/
def Site (σ : Val) : Prop := Front σ ∧ ∃ w a b d q k, Core σ w a b d q k

theorem PosIn.core {σ : Val} {E : M.Env} {s : M.State} {j : ℕ} (P : PosIn σ E s j) : ∃ a b d q k, Core σ (E.rom s.pc) a b d q k := by
  obtain ⟨q, hq, hQ⟩ := exists_bits σ Chip.quo 32 P.quo
  exact ⟨_, _, _, BitVec.ofNat 32 q, 8,
    { one := P.one, e8 := P.e8, e10 := P.e10, e12 := P.e12, e14 := P.e14, e16 := P.e16, e18 := P.e18, e20 := P.e20
      op := List.mem_append_left _ P.op, rom := P.rom, own := P.own, place := ⟨j, P.j⟩, jbin := P.jbin, index := ⟨_, Nat.mod_lt _ (by norm_num), P.w⟩
      regA := P.regA, regB := P.regB, regC := P.regC
      quo := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]; exact hQ
      digit := fun k hk => by rw [P.digit k hk, B_false (by omega)]
      mem1 := P.mem1, data1 := P.data1, text1 := P.text1
      dig := fun p r b h1 h2 hr hb => by
        rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
        · exact P.dig1 r b hr hb
        · exact P.dig r b hr hb
      carry1 := P.carry1 }⟩

theorem PosM.core {σ : Val} {E : M.Env} {s : M.State} {j v t q : ℕ} (P : PosM σ E s j v t q) : ∃ a b d q k, Core σ (E.rom s.pc) a b d q k :=
  ⟨_, _, _, BitVec.ofNat 32 q, t,
    { one := P.one, e8 := P.e8, e10 := P.e10, e12 := P.e12, e14 := P.e14, e16 := P.e16, e18 := P.e18, e20 := P.e20
      op := List.mem_append_right _ P.op, rom := P.rom, own := P.own, place := ⟨j, P.j⟩, jbin := P.jbin, index := ⟨_, Nat.mod_lt _ (by norm_num), P.w⟩
      regA := P.regA, regB := P.regB, regC := P.regC, quo := P.hQ, digit := P.digit
      mem1 := P.mem1, data1 := P.data1, text1 := P.text1, dig := P.dig, carry1 := P.carry1 }⟩

/-! ### the first part: counters at a reset, and the mark of an open tool call -/

/-- at a reset a counter reads 0 -/
theorem cnt_read0 {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (S : St) (h0 : σ n 0 = 1) (hr : ev (σ n) reset = 1) :
    vhOut σ n [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) S dest = 0 := by
  have := vhOut_tab σ n 1 [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) S (fun _ => cst 128) (fun _ => dest) rfl rfl dest
  rw [this, cnt_query h0 (Or.inr hr), ite_eq_left hr]
  simp only [Finset.sum_range_one, ite_true, readCol_nil, mul_zero]

/-- a counter without a reset and without a step: its row stays, and the row of the constant is written -/
theorem cnt_still {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (S : St) (h0 : σ n 0 = 1) (hr : ev (σ n) reset = 0) (hs : ev (σ n) stp = 0) :
    (∀ c, stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S 0 c = S 0 c) ∧
      ∀ c, stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S 1 c = if c < 2 then 16777216 else 0 := by
  have ha : (0 : ℚ) < ev (σ n) (cntVH reset stp dest).b := by show 0 < ev (σ n) always; unfold always; rw [ev_cst _ h0]; norm_num
  have hd : ev (σ n) (cntVH reset stp dest).a = 0 := by
    show ev (σ n) (smul 110 stp ++ smul 238 reset) = _; rw [ev_append, ev_smul, ev_smul, hr, hs]; push_cast; ring
  constructor <;> intro c <;> unfold stepSt <;> rw [cnt_keys h0 (Or.inl hr), ite_eq_right (c := ev (σ n) reset = 1) (by rw [hr]; norm_num)]
  · rw [ite_eq_right (by simp), hd, fade_zero, one_mul]
  · rw [ite_eq_left ⟨by simp, ha⟩]
    show newRow σ n (refCh (neg reset) ++ [bitCh 2 reset]) c = _
    rw [cnt_new h0 (Or.inl hr), hr]
    by_cases h2 : c < 2
    · rw [ite_eq_left h2, ite_eq_left h2]; norm_num
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : c = 2
      · rw [ite_eq_left h3]; norm_num
      · rw [ite_eq_right h3]

/-- what the first part gives to the three counters and to the mark of an open tool call -/
theorem part1_vals (σ : Vals) (n : ℕ) (S : ℕ → ℕ → St) :
    partOut σ n heads1 S 302 = vhOut σ n [pick 0 (neg isJR), pick 1 (neg isJR)] (cntVH isJR commitStep 302) (S 1 0) 302 ∧
    partOut σ n heads1 S 303 = vhOut σ n [pick 0 (neg recStart), pick 1 (neg recStart)] (cntVH recStart (neg recStart ++ smul (-1) isText) 303) (S 2 0) 303 ∧
    partOut σ n heads1 S 304 = vhOut σ n [pick 0 (neg vReset), pick 1 (neg vReset)] (cntVH vReset (neg vReset ++ smul (-1) isText) 304) (S 3 0) 304 ∧
    partOut σ n heads1 S 438 = vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) (S 5 0) 438 := by
  have z0 : ∀ v, 302 ≤ v → vhOut σ n [pick 0 (cst 1)] (regVH 16 (fun i => pJ i ++ pR i) isJR (fun i => 286 + i)) (S 0 0) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest fun i hi => by omega)
  have z4 : ∀ v, v ≠ 437 → vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isGO) (isGO ++ isHALT) (fun _ => 437)) (S 4 0) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest fun _ _ => Ne.symm hv)
  have z5 : ∀ v, v ≠ 438 → vhOut σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) (S 5 0) v = 0 :=
    fun v hv => vhOut_zero _ _ _ _ _ _ (reg_dest fun _ _ => Ne.symm hv)
  have zc : ∀ (r s : Form) (d v : ℕ) (R : St), v ≠ d → vhOut σ n [pick 0 (neg r), pick 1 (neg r)] (cntVH r s d) R v = 0 :=
    fun r s d v R hv => vhOut_zero _ _ _ _ _ _ (cnt_dest (Ne.symm hv))
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [part1_out]
  · rw [z0 _ (by norm_num), zc recStart _ 303 _ _ (by norm_num), zc vReset _ 304 _ _ (by norm_num), z4 _ (by norm_num), z5 _ (by norm_num)]; ring
  · rw [z0 _ (by norm_num), zc isJR _ 302 _ _ (by norm_num), zc vReset _ 304 _ _ (by norm_num), z4 _ (by norm_num), z5 _ (by norm_num)]; ring
  · rw [z0 _ (by norm_num), zc isJR _ 302 _ _ (by norm_num), zc recStart _ 303 _ _ (by norm_num), z4 _ (by norm_num), z5 _ (by norm_num)]; ring
  · rw [z0 _ (by norm_num), zc isJR _ 302 _ _ (by norm_num), zc recStart _ 303 _ _ (by norm_num), zc vReset _ 304 _ _ (by norm_num), z4 _ (by norm_num)]; ring

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S)
include T

theorem front_reset {n : ℕ} (hn : 3 ≤ n) : (ev (σ n) isJR = 1 → ev (σ n) xn = 0) ∧ (ev (σ n) recStart = 1 → ev (σ n) xj = 0) ∧ (ev (σ n) vReset = 1 → ev (σ n) xv = 0) := by
  have h0 := T.one hn
  obtain ⟨a, b, c, _⟩ := part1_vals σ n (fun j x => S 1 j x n)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold xn; rw [ev_dim, T.made n hn 1 302 (Or.inl ⟨by norm_num, by norm_num⟩)]; exact a.trans (cnt_read0 _ h0 h)
  · unfold xj; rw [ev_dim, T.made n hn 1 303 (Or.inl ⟨by norm_num, by norm_num⟩)]; exact b.trans (cnt_read0 _ h0 h)
  · unfold xv; rw [ev_dim, T.made n hn 1 304 (Or.inl ⟨by norm_num, by norm_num⟩)]; exact c.trans (cnt_read0 _ h0 h)

/-- the row of the mark of an open tool call never changes -/
theorem arm_row (n : ℕ) (hn : 2 ≤ n) : S 1 5 0 n = S 1 5 0 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h3 : 3 ≤ n + 1 := by omega
    have st := T.state (n + 1) h3 1 5 0 _ rfl _ rfl
    rw [show n + 1 - 1 = n from rfl] at st
    rw [st, ← ih]
    exact stepSt_closed (T.one h3) _ _ (v := regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) rfl rfl (by rw [ev_append, T.tco0 h3, T.tcc0 h3]; ring)

variable {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
include L

theorem armed_bool {n : ℕ} (hn : 3 ≤ n) : Bool01 (σ n) armed := by
  have h0 := T.one hn
  have r := arm_row T n (by omega)
  unfold armed Bool01
  rw [ev_dim, T.made n hn 1 438 (Or.inr (Or.inr rfl)), show headsOf 1 = heads1 from rfl, (part1_vals σ n (fun j x => S 1 j x n)).2.2.2]
  rcases L.arm with h | ⟨a, h⟩
  · left; exact reg_read_empty h0 (fun c => by rw [r]; exact h c) 438
  · have := reg_read (S := S 1 5 0 n) (f := fun _ => isTCO) (g := isTCO ++ isTCC) (dest := fun _ => 438) (m := 1) h0 (fun c => by rw [r]; exact h c) 0 (by norm_num)
      (fun j hj _ => by omega)
    beta_reduce at this
    rw [this]
    by_cases hc : a.testBit 0 = true
    · right; exact B_true hc
    · left; exact B_false hc

/-! ### the counter of caught text tokens -/

/-- no machine token is caught -/
theorem capw0 {n : ℕ} (hn : 3 ≤ n) : σ n capwId = 0 := by
  have h0 := T.one hn
  have t0 : ev (σ n) isText = B False := by rw [T.text0 hn]; simp [B]
  have s0 : ev (σ n) isTCO = B False := by rw [T.tco0 hn]; simp [B]
  rcases armed_bool T L hn with h | h
  · rw [capw_val h0 (T.ff n hn 2) (a := False) t0 (by rw [h]; simp [B]) s0]; simp [B]
  · rw [capw_val h0 (T.ff n hn 2) (a := True) t0 (by rw [h]; simp [B]) s0]; simp [B]

theorem cap_state (n : ℕ) (hn : 2 ≤ n) : (∀ c, S 3 0 0 n 0 c = S 3 0 0 2 0 c) ∧ (3 ≤ n → ∀ c, S 3 0 0 n 1 c = if c < 2 then 16777216 else 0) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  | succ n hn ih =>
    have h3 : 3 ≤ n + 1 := by omega
    have st := T.state (n + 1) h3 3 0 0 _ rfl _ rfl
    rw [show n + 1 - 1 = n from rfl] at st
    obtain ⟨a, b⟩ := cnt_still (reset := isTCO) (stp := dim capwId) (dest := 440) (S 3 0 0 n) (T.one h3) (T.tco0 h3) (by rw [ev_dim]; exact capw0 T L h3)
    exact ⟨fun c => by rw [st]; exact (a c).trans (ih.1 c), fun _ c => by rw [st]; exact b c⟩

/-- the counter of caught text tokens reads 0 or a power of one half -/
theorem cap_val (hc : CapRow (S 3 0 0 2)) {n : ℕ} (hn : 3 ≤ n) : σ n 440 = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n 440 = (1 / 2) ^ k := by
  have h0 := T.one hn
  have t0 := T.tco0 hn
  obtain ⟨a, b⟩ := cap_state T L n (by omega)
  have b := b hn
  have out : partOut σ n heads3 (fun j x => S 3 j x n) 440 =
      vhOut σ n [pick 0 (neg isTCO), pick 1 (neg isTCO)] (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) 440 := by
    simp only [partOut, heads3, numbered, List.sum_cons, List.sum_nil, add_zero, hd_cnt]
  rw [T.made n hn 3 440 rfl, show headsOf 3 = heads3 from rfl, out]
  rcases hc with h | ⟨k, k1, h⟩
  · left
    rw [vhOut_tab σ n 1 _ (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) (fun _ => cst 128) (fun _ => 440) rfl rfl 440, cnt_query h0 (Or.inl t0),
      ite_eq_right (c := ev (σ n) isTCO = 1) (by rw [t0]; norm_num)]
    simp only [Finset.sum_range_one, ite_true, ev_cst _ h0]
    rw [readCol_two (S 3 0 0 n) 0 1 2 16777216 (by norm_num) (by rw [a, b, h]; norm_num), a, b, h]; norm_num
  · right
    refine ⟨k, k1, ?_⟩
    have := cnt_read (S := S 3 0 0 n) (reset := isTCO) (stp := dim capwId) (dest := 440) h0 (k := k) (fun c => by rw [a]; exact h c) (fun _ => b) (Or.inl t0)
    rw [ite_eq_right (c := ev (σ n) isTCO = 1) (by rw [t0]; norm_num)] at this
    exact this

/-! ### the half sums -/

/-- the half sum of the code memory: a byte, or 0 -/
theorem rom_half {n : ℕ} (hn : 3 ≤ n) {w : ℕ} (hw : Bits (σ n) wF 16 w) (hw16 : w < 65536) (b : ℕ) (hb : b < 4) : ∃ y : ℕ, y ≤ 255 ∧ σ n (2918 + b) = (y : ℚ) / 256 := by
  have h0 := T.one hn
  have st5 : ∀ h, h < 16 → ∀ x, x < 2 → S 5 h x n = S 5 h x 2 := fun h hh x hx =>
    static_table T (l := 5) (j := h) (rw := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) h)
      (sel := fun half k x => litsOf [wF 3] half ++ litsOf (row wF 0 3) k ++ litsOf [wF 10] x) (dest := fun b => 2918 + b) (tab_get 16 (fun h => romHead h fun b => 2918 + b) h hh) hx n (by omega)
  have e5 : σ n (2918 + b) = ∑ h ∈ Finset.range 16, if w / 2048 = h then (M.byte (E.rom w) b : ℚ) / 256 else 0 := by
    rw [T.made n hn 5 (2918 + b) (show _ ∧ _ from ⟨by omega, by omega⟩), show headsOf 5 = tab 16 (fun h => romHead h fun b => 2918 + b) from rfl, partOut_tab]
    apply Finset.sum_congr rfl
    intro h hh
    have hh' := Finset.mem_range.mp hh
    exact rom_head h0 hw hw16 (by omega) (dest := fun b => 2918 + b) (fun x hx r hr c => by
      show S 5 h x n r c = _
      rw [st5 h hh' x hx]; have := L.rom h (by omega) x hx r hr c; rwa [ite_eq_left hh'] at this) b hb (fun j _ hj => by omega)
  rw [e5]
  by_cases hlt : w / 2048 < 16
  · exact ⟨M.byte (E.rom w) b, byte_le _ _, by rw [Finset.sum_ite_eq (Finset.range 16) (w / 2048), ite_eq_left (Finset.mem_range.mpr hlt)]⟩
  · exact ⟨0, by norm_num, by rw [Finset.sum_eq_zero fun h hh => ite_eq_right (by have := Finset.mem_range.mp hh; omega)]; simp⟩

omit L in
/-- the half sum of the working memory: a bit, or 0 -/
theorem ram_half {n : ℕ} (hn : 3 ≤ n) {ram : ℕ → Word} (h1 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x n) r (ram (ramIdx h x r)))
    {e : ℕ} (he : Bits (σ n) EA 32 e) : ∀ i, i < 32 → Bool01 (σ n) (dim (2922 + i)) := by
  intro i hi
  have h0 := T.one hn
  have a1 : σ n (2922 + i) = ∑ h ∈ Finset.range 16, if e / 16384 % 2 * 16 + e / 4 % 16 = h then B ((ram (e % 32768 / 4)).toNat.testBit i = true) else 0 := by
    rw [T.made n hn 13 (2922 + i) (show _ ∧ _ from ⟨by omega, by omega⟩), show headsOf 13 = tab 16 (fun h => ramHead h fun i => 2922 + i) from rfl, partOut_tab]
    apply Finset.sum_congr rfl
    intro h hh
    exact ram_head h0 he (by have := Finset.mem_range.mp hh; omega) (dest := fun i => 2922 + i) (fun x hx r hr => h1 h (Finset.mem_range.mp hh) x hx r hr)
      (fun j k _ _ h => by omega) i hi
  unfold Bool01
  rw [ev_dim, a1, Finset.sum_ite_eq (Finset.range 16) (e / 16384 % 2 * 16 + e / 4 % 16)]
  split_ifs
  · unfold B; split_ifs <;> simp
  · left; rfl

/-! ### from the counters of a position to its first values -/

theorem front_of (hc : CapRow (S 3 0 0 2)) {n : ℕ} (hn : 3 ≤ n) {c : Ctl} (F : FrontVals (σ n) c)
    (h16 : c.anchor < 65536) (h63 : c.n ≤ 63) (jump0 : Tok.jr (tok n) → c.n = 0) (begin0 : Tok.begins (tok n) → c.j = 0)
    (quot0 : Tok.begins (tok n) ∨ Tok.quot (tok n) → c.v = 0) (j1 : c.j ≤ 15 ∨ c.j = 66) (v1 : c.v ≤ 80) {ram : ℕ → Word}
    (h1 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x n) r (ram (ramIdx h x r))) {e : ℕ} (he : Bits (σ n) EA 32 e) {w : ℕ}
    (hw : Bits (σ n) wF 16 w) (hw16 : w < 65536) : Front (σ n) where
  tok := ⟨tok n, fun v hv => by
    by_cases h : (132 ≤ v ∧ v < 153) ∨ v = 155
    · exact T.code n hn v h
    · exact T.feat n hn v ⟨hv, fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩⟩
  e2 := T.ff n hn 2
  e4 := T.ff n hn 4
  anchor := ⟨c.anchor, h16, F.anchor⟩
  n := ⟨c.n, h63, by
    by_cases h : Tok.jr (tok n)
    · have r : ev (σ n) isJR = 1 := by rw [T.jr hn, B_true h]
      exact Or.inl ⟨r, jump0 h, (front_reset T hn).1 r⟩
    · have z : ev (σ n) isJR = 0 := by rw [T.jr hn, B_false h]
      exact Or.inr ⟨z, F.n z⟩⟩
  j := ⟨c.j, j1, by
    by_cases h : Tok.begins (tok n)
    · have r : ev (σ n) recStart = 1 := by rw [T.recStart hn, B_true h]
      exact Or.inl ⟨r, begin0 h, (front_reset T hn).2.1 r⟩
    · have z : ev (σ n) recStart = 0 := by rw [T.recStart hn, B_false h]
      exact Or.inr ⟨z, F.j z⟩⟩
  v := ⟨c.v, v1, by
    by_cases h : Tok.begins (tok n) ∨ Tok.quot (tok n)
    · have r : ev (σ n) vReset = 1 := by rw [T.vReset hn, B_true h]
      exact Or.inl ⟨r, quot0 h, (front_reset T hn).2.2 r⟩
    · have z : ev (σ n) vReset = 0 := by rw [T.vReset hn, B_false h]
      exact Or.inr ⟨z, F.v z⟩⟩
  run := bool_of_B F.run
  armed := F.armed
  cap := cap_val T L hc hn
  half5 := rom_half T L hn hw hw16
  half13 := ram_half T hn h1 he

end

/-! ### every position of a run -/

/-- Position `n` stands inside a record: after `j` of its tokens, at one of the operations covered. -/
def Inside (E : M.Env) (tok : ℕ → Tok) (σ : Vals) (S : States) (n : ℕ) : Prop :=
  (∃ s j, Inv E tok σ S n s j ∧ M.opOf (E.rom s.pc) ∈ baseOps ∧ j ≤ 15) ∨
    ∃ s j v g, InvM E tok σ S n s j v g ∧ M.opOf (E.rom s.pc) ∈ mOps ∧ j ≤ 15 ∧ v ≤ 3 ∧ j - v - 1 ≤ 8

/-- the tokens of a record of the base set before the last one -/
theorem M.inner_tok {E : M.Env} {s : M.State} {r : M.Step} (hr : M.step E s = some r) {i : ℕ} (hi : i + 1 < r.toks.length) :
    ∃ t, r.toks[i]? = some t ∧ t.fam ∈ [M.fV, M.fFLT, M.fHEX] := by
  have R := M.step_rec hr
  cases R with
  | refresh h => exact absurd hi (by simp)
  | silent h => exact absurd hi (by simp)
  | goto w h hb => exact absurd hi (by simp)
  | call w h hb => exact absurd hi (by simp)
  | word h ho he => exact absurd hi (by simp)
  | halt h ho => exact absurd hi (by simp)
  | value v h hw hr =>
    obtain ⟨t, h1, h2⟩ := valRec_inner v hi
    exact ⟨t, h1, by rw [h2]; simp⟩
  | part m h ho he =>
    have : i + 1 < 4 := by simpa using hi
    have : i < 3 := by omega
    interval_cases i <;> exact ⟨_, rfl, by simp⟩
  | fault c h =>
    have ln : (M.faultRec c s.pc).length = 10 := by unfold M.faultRec; simp
    have : i < 9 := by rw [show (⟨M.faultRec c s.pc, none⟩ : M.Step).toks = M.faultRec c s.pc from rfl, ln] at hi; omega
    unfold M.faultRec; interval_cases i <;> exact ⟨_, rfl, by simp⟩

/-- a record of the base set has at most ten tokens -/
theorem M.step_len {E : M.Env} {s : M.State} {r : M.Step} (hr : M.step E s = some r) : r.toks.length ≤ 10 := by
  have R := M.step_rec hr
  cases R with
  | value v h hw hr => have := (valRec_len v).2; show (M.valRec v).length ≤ 10; omega
  | fault c h => show (M.faultRec c s.pc).length ≤ 10; unfold M.faultRec; simp
  | _ => simp

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
include T L

/-- inside the record of a multiplication or a division: `f i` tokens stand behind the last quotient token -/
theorem InvM.walk {n : ℕ} {s : M.State} {g : ℕ → ℕ} (J : InvM E tok σ S n s 0 0 g) (f : ℕ → ℕ) (f0 : f 0 = 0) (m : ℕ)
    (hm : ∀ i, i < m → (tok (n + 1 + i)).fam ∈ [M.fV, M.fQS, M.fQD] ∧ (if (tok (n + 1 + i)).fam = M.fV then f i + 1 else 0) = f (i + 1)) :
    ∃ g', InvM E tok σ S (n + m) s m (f m) g' := by
  induction m with
  | zero => exact ⟨g, by rw [f0]; exact J⟩
  | succ m ih =>
    obtain ⟨g', I⟩ := ih fun i hi => hm i (by omega)
    obtain ⟨h1, h2⟩ := hm m (by omega)
    rw [show n + 1 + m = n + m + 1 by omega] at h1 h2
    have := I.mid T L h1
    rw [h2] at this
    exact ⟨_, this⟩

variable {N : ℕ} (G : Greedy tok σ N)
include G

/-- the positions inside the record of one step -/
theorem Inv.inside {n : ℕ} {s : M.State} (I : Inv E tok σ S n s 0) (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r)
    (hN : n + r.toks.length ≤ N) (m : ℕ) (hm : m < r.toks.length) : Inside E tok σ S (n + m) := by
  rcases List.mem_append.mp hop with h | h
  · have nb : ∀ u ∈ baseOps, u ∉ M.mulOps ∧ u ∉ M.divOps := by decide
    have hb : M.step E s = some r := by
      rcases M.stepM_cases hr with hb | ⟨_, hu, _⟩ | ⟨_, hu, _⟩
      · exact hb
      · exact absurd hu (nb _ h).1
      · exact absurd hu (nb _ h).2
    have ln := M.step_len hb
    exact Or.inl ⟨s, m, (I.walk T L G h hb m (by omega) fun i hi => M.inner_tok hb (by omega)).1, h, by omega⟩
  · obtain ⟨K, _⟩ := I.recordM T L G h hr hN
    obtain ⟨g, J⟩ := I.toM
    -- the first position of the record
    by_cases m0 : m = 0
    · subst m0; exact Or.inr ⟨s, 0, 0, g, J, h, by norm_num, by norm_num, by norm_num⟩
    have h63 : s.n ≠ 63 := by
      intro h63
      have hs := hr
      unfold M.stepM at hs
      rw [ite_eq_left h63] at hs
      unfold M.step at hs
      rw [ite_eq_left h63] at hs
      simp only [Option.some.injEq] at hs
      subst hs
      exact m0 (by simpa using hm)
    have ops : M.opOf (E.rom s.pc) ∈ M.mulOps ∨ M.opOf (E.rom s.pc) ∈ M.divOps := by
      have : ∀ u ∈ mOps, u ∈ M.mulOps ∨ u ∈ M.divOps := by decide
      exact this _ h
    rcases M.stepM_cases hr with hb | ⟨_, hu, x, _, rfl⟩ | ⟨_, hu, rfl⟩
    · rw [M.step_none h63 ops] at hb; simp at hb
    · -- a multiplication or a shifted addition
      by_cases hrd : M.rdOf (E.rom s.pc) = 0
      · unfold M.finish at hm; rw [ite_eq_left hrd] at hm; exact absurd (by simpa using hm) m0
      have tk : (M.finish s (M.rdOf (E.rom s.pc)) x).toks = M.valRec x := by unfold M.finish; rw [ite_eq_right hrd]
      rw [tk] at K hm
      have len := valRec_len x
      obtain ⟨g', J'⟩ := J.walk T L id rfl m fun i hi => by
        obtain ⟨t, h1, h2⟩ := valRec_inner x (i := i) (by omega)
        rw [K i t h1, h2]
        exact ⟨by simp, ite_eq_left rfl⟩
      exact Or.inr ⟨s, m, m, g', J', h, by omega, by omega, by omega⟩
    · -- a division
      by_cases hrd : M.rdOf (E.rom s.pc) = 0
      · unfold M.finishDiv at hm; rw [ite_eq_left hrd] at hm; exact absurd (by simpa using hm) m0
      generalize divSpec (M.opOf (E.rom s.pc)) (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc))) = x at K hm
      generalize s.get (M.rs1Of (E.rom s.pc)) = a at K hm
      generalize s.get (M.rs2Of (E.rom s.pc)) = b at K hm
      have tk : (M.finishDiv s (M.opOf (E.rom s.pc)) (M.rdOf (E.rom s.pc)) a b x).toks = M.digitRec (M.opOf (E.rom s.pc)) a b ++ M.valRec x := by
        unfold M.finishDiv; rw [ite_eq_right hrd]
      rw [tk] at K hm
      have len := valRec_len x
      have k8 := M.firstDigit_le (M.opOf (E.rom s.pc)) a b
      rw [List.length_append, M.digitRec_length] at hm
      obtain ⟨g', J'⟩ := J.walk T L (fun i => i - (9 - M.firstDigit (M.opOf (E.rom s.pc)) a b)) (Nat.zero_sub _) m fun i hi => by
        have dt := M.div_tok (M.opOf (E.rom s.pc)) a b x i
        by_cases i0 : i = 0
        · rw [ite_eq_left i0] at dt
          rw [K i _ dt]
          exact ⟨by simp, by rw [ite_eq_right (show ¬M.fQS = M.fV by decide)]; omega⟩
        · rw [ite_eq_right i0] at dt
          by_cases i1 : i ≤ 8 - M.firstDigit (M.opOf (E.rom s.pc)) a b
          · rw [ite_eq_left i1] at dt
            rw [K i _ dt]
            exact ⟨by simp, by rw [ite_eq_right (show ¬M.fQD = M.fV by decide)]; omega⟩
          · rw [ite_eq_right i1] at dt
            obtain ⟨t, h1, h2⟩ := valRec_inner x (i := i - (9 - M.firstDigit (M.opOf (E.rom s.pc)) a b)) (by omega)
            rw [K i t (dt.trans h1), h2]
            exact ⟨by simp, by rw [ite_eq_left rfl]; omega⟩
      exact Or.inr ⟨s, m, _, g', J', h, by omega, by omega, by omega⟩

/-- the positions of any number of steps -/
theorem inside_run (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s) (hN : 3 + l.length ≤ N) :
    ∀ n, 3 ≤ n → n < 3 + l.length → Inside E tok σ S n := by
  induction h with
  | start => intro n h1 h2; simp at h2; omega
  | step h hop hr hn' ih =>
    rename_i l t s' r
    intro n h1 h2
    rw [List.length_append] at h2 hN
    by_cases hlt : n < 3 + l.length
    · exact ih (by omega) n h1 hlt
    · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + l.length + m := ⟨n - (3 + l.length), by omega⟩
      exact (run_right T L G ha hn h (by omega)).2.inside T L G hop hr (by omega) m (by omega)

omit G in
/-- what holds at a position inside a record -/
theorem Inside.site (hc : CapRow (S 3 0 0 2)) {n : ℕ} (h : Inside E tok σ S n) : Site (σ n) := by
  rcases h with ⟨s, j, I, hop, h15⟩ | ⟨s, j, v, g, I, hop, h15, h3, h8⟩
  · have P := I.posIn T L hop
    obtain ⟨_, _, _, _, _, C⟩ := P.core
    obtain ⟨e, _, _, he⟩ := P.adder
    obtain ⟨_, h9, h10, _⟩ := baseFams_ok _ I.fam
    exact ⟨front_of T L hc I.pos I.front I.anchor I.count I.jump0 I.begin0
      (fun h => h.elim I.begin0 fun h => by rcases h with h | h; exacts [absurd h h9, absurd h h10]) (Or.inl h15) (by show j ≤ 80; omega) I.ram1 he P.w (Nat.mod_lt _ (by norm_num)), _, _, _, _, _, _, C⟩
  · have P := I.posM T L hop (by omega) h3 h8
    obtain ⟨_, _, _, _, _, C⟩ := P.core
    exact ⟨front_of T L hc I.pos I.front I.anchor I.count I.jump0 (fun h => (I.begin0 h).1) (fun h => h.elim (fun h => (I.begin0 h).2) I.quot0)
      (Or.inl h15) (by show v ≤ 80; omega) I.ram1 P.adder0.2 P.w
      (Nat.mod_lt _ (by norm_num)), _, _, _, _, _, _, C⟩

/-- **Every position of a run.**  Let a run say the records `l` of any number of steps.  At every position from the start token on, before the last token of `l`, all that `Site`
says holds. -/
theorem site_of_run (hc : CapRow (S 3 0 0 2)) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok}
    {s : M.State} (h : Said E s0 l s) (hN : 3 + l.length ≤ N) : ∀ n, 3 ≤ n → n < 3 + l.length → Site (σ n) :=
  fun n h1 h2 => (inside_run T L G ha hn h hN n h1 h2).site T L hc

/-- … and also inside the record of the next step, when this step ends the run with a fault. -/
theorem site_of_next (hc : CapRow (S 3 0 0 2)) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok}
    {s : M.State} (h : Said E s0 l s) (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (hN : 3 + (l ++ r.toks).length ≤ N) :
    ∀ n, 3 ≤ n → n < 3 + (l ++ r.toks).length → Site (σ n) := by
  intro n h1 h2
  rw [List.length_append] at h2 hN
  by_cases hlt : n < 3 + l.length
  · exact site_of_run T L G hc ha hn h (by omega) n h1 hlt
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 + l.length + m := ⟨n - (3 + l.length), by omega⟩
    exact ((run_right T L G ha hn h (by omega)).2.inside T L G hop hr (by omega) m (by omega)).site T L hc

end

end Chip
