/-
Chip.Between: text between two runs.  A token of the text writes into three tables only: it opens or closes a tool call (the flag), it is counted, and it is caught in the text buffer while a call is
open.  Registers, memory, program counter, code and read-only data stay as they are, so the states behind the text are loaded states again, with another text buffer.
-/
import Chip.Later

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the tokens of the text that open and close a tool call -/
def qOpen : ℕ := 248058
def qClose : ℕ := 248059

/-- One position with a token of the text, as the named circuit sees it: the values of the token's row, the units of the first feed-forward part, the steps of all states, and the flag of an open call
as it is read. -/
structure TextAt (txt : ℕ → ℕ) (σ : Vals) (S : States) (n q : ℕ) : Prop where
  one : σ n 0 = 1
  ff2 : Eqns (σ n) nodes2
  val : ∀ v, 0 < v → v < 286 → σ n v = textFeat txt q v
  state : ∀ l j x, ∀ h : HD, (headsOf l)[j]? = some h → ∀ v : VH, h.vh[x]? = some v → S l j x n = stepSt σ n h.k v (S l j x (n - 1))
  flag : σ n 438 = partOut σ n heads1 (fun j x => S 1 j x n) 438

/-- a written row whose channels are bits is the row of these bits -/
theorem newRow_bits {σ : Vals} {n m b : ℕ} {ch : ℕ → Ch} (h0 : σ n 0 = 1) (hc : ∀ i, i < m → (ch i).i = 2 + i)
    (hb : ∀ i, i < m → chv σ n (ch i) = 128 * B (b.testBit i = true)) (c : ℕ) : newRow σ n (refCh (cst 1) ++ tab m ch) c = bitRow m b c := by
  rw [newRow_ref (cst 1) ch hc]
  by_cases h2 : c < 2
  · rw [ite_eq_left h2, bitRow_const h2, ev_smul, ev_cst _ h0]; norm_num
  · rw [ite_eq_right h2]
    by_cases hm : c < 2 + m
    · rw [ite_eq_left hm, bitRow_bit h2 hm, hb (c - 2) (by omega)]
      exact max_eq_left (by have := B_nonneg (b.testBit (c - 2) = true); linarith)
    · rw [ite_eq_right hm, bitRow_out h2 hm]

section
variable {txt : ℕ → ℕ} {σ : Vals} {S : States} {n q : ℕ} (H : TextAt txt σ S n q)
include H

/-! ### the values of the token -/

/-- a sum of marks and payload bits of the machine's tokens is 0 -/
theorem TextAt.low (f : Form) (hf : ∀ e ∈ f, 0 < e.1 ∧ e.1 < 132) : ev (σ n) f = 0 := by
  induction f with
  | nil => rfl
  | cons e f ih =>
    obtain ⟨v, c⟩ := e
    obtain ⟨a, b⟩ := hf _ List.mem_cons_self
    simp only at a b
    rw [ev_cons, ih fun e he => hf e (List.mem_cons_of_mem _ he), H.val v a (by omega)]
    unfold textFeat textPat
    rw [ite_eq_right (by omega), ite_eq_left b, val_zero]; ring

theorem TextAt.opens : ev (σ n) isTCO = B (q = qOpen) := by
  show ev (σ n) (dim 156) = _
  rw [ev_dim, H.val 156 (by norm_num) (by norm_num)]
  unfold textFeat textPat
  norm_num
  rw [val_bitP]; exact B_congr ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by rw [h]; rfl⟩
theorem TextAt.closes : ev (σ n) isTCC = B (q = qClose) := by
  show ev (σ n) (dim 157) = _
  rw [ev_dim, H.val 157 (by norm_num) (by norm_num)]
  unfold textFeat textPat
  norm_num
  rw [val_bitP]; exact B_congr ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by rw [h]; rfl⟩
theorem TextAt.isTxt : ev (σ n) isText = B True := by
  show ev (σ n) (dim 153) = _
  rw [ev_dim, H.val 153 (by norm_num) (by norm_num)]
  unfold textFeat textPat
  norm_num
  have := val_bitP true
  simpa [bitP, B] using this
/-- bit `i` of the first 16 bytes of the token's spelling -/
theorem TextAt.byteBit (i : ℕ) (hi : i < 128) : ev (σ n) (dim (158 + i)) = B ((txt q).testBit i = true) := by
  rw [ev_dim, H.val (158 + i) (by omega) (by omega)]
  unfold textFeat textPat
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), val_bitP, Nat.add_sub_cancel_left]

/-! ### the flag of an open call and the counter of caught tokens -/

/-- the flag: set by the opening token, cleared by the closing one, kept by every other token -/
theorem TextAt.arm : (q = qOpen → ∀ c, S 1 5 0 n 0 c = bitRow 1 1 c) ∧ (q = qClose → ∀ c, S 1 5 0 n 0 c = bitRow 1 0 c) ∧
    (q ≠ qOpen → q ≠ qClose → S 1 5 0 n = S 1 5 0 (n - 1)) := by
  have st := H.state 1 5 0 _ rfl _ rfl
  have g : ev (σ n) (isTCO ++ isTCC) = B (q = qOpen) + B (q = qClose) := by rw [ev_append, H.opens, H.closes]
  refine ⟨fun h c => ?_, fun h c => ?_, fun h1 h2 => ?_⟩
  · rw [st]
    exact reg_write (dest := fun _ => 438) (f := fun _ => isTCO) (g := isTCO ++ isTCC) (m := 1) (b := 1) _ H.one
      (by rw [g, B_true h, B_false (by rw [h]; decide)]; norm_num) (fun i hi => by rw [H.opens, B_true h, show i = 0 by omega]; simp [B]) c
  · rw [st]
    exact reg_write (dest := fun _ => 438) (f := fun _ => isTCO) (g := isTCO ++ isTCC) (m := 1) (b := 0) _ H.one
      (by rw [g, B_true h, B_false (by rw [h]; decide)]; norm_num) (fun i hi => by rw [H.opens, B_false (by rw [h]; decide), show i = 0 by omega]; simp [B]) c
  · rw [st]
    exact stepSt_closed H.one _ _ (v := regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) rfl rfl (by rw [g, B_false h1, B_false h2]; norm_num)

/-- the flag as it is read -/
theorem TextAt.armed_of {b : Bool} (h : (b = false ∧ ∀ c, S 1 5 0 n 0 c = 0) ∨ ∀ c, S 1 5 0 n 0 c = bitRow 1 (if b then 1 else 0) c) : ev (σ n) armed = B (b = true) := by
  show ev (σ n) (dim 438) = _
  rw [ev_dim, H.flag, (part1_vals σ n (fun j x => S 1 j x n)).2.2.2]
  rcases h with ⟨rfl, h⟩ | h
  · rw [reg_read_empty H.one h 438]; simp [B]
  · have := reg_read (S := S 1 5 0 n) (f := fun _ => isTCO) (g := isTCO ++ isTCC) (dest := fun _ => 438) (m := 1) H.one h 0 (by norm_num) (fun j hj _ => by omega)
    beta_reduce at this
    rw [this]; cases b <;> simp [B]

/-- the token is caught: a call is open, and the token does not open one -/
theorem TextAt.caught {b : Bool} (h : ev (σ n) armed = B (b = true)) : σ n capwId = B (b = true ∧ q ≠ qOpen) := by
  rw [capw_val H.one H.ff2 H.isTxt h H.opens]; exact B_congr (by simp)

/-- the counter: 0 at the opening token, one more at a caught token, else as before -/
theorem TextAt.count {b : Bool} (h : ev (σ n) armed = B (b = true)) :
    (q = qOpen → CntRow (S 3 0 0 n) 0) ∧ (q ≠ qOpen → b = false → ∀ c, S 3 0 0 n 0 c = S 3 0 0 (n - 1) 0 c) ∧
      (q ≠ qOpen → b = true → ∀ k, CntRow (S 3 0 0 (n - 1)) k → CntRow (S 3 0 0 n) (k + 1)) := by
  have st := H.state 3 0 0 _ rfl _ rfl
  have w := H.caught h
  refine ⟨fun e => ?_, fun e hb c => ?_, fun e hb k hk => ?_⟩
  · rw [st]; exact cnt_reset (reset := isTCO) (stp := dim capwId) (dest := 440) _ H.one (by rw [H.opens, B_true e])
  · rw [st]
    exact (cnt_still (reset := isTCO) (stp := dim capwId) (dest := 440) _ H.one (by rw [H.opens, B_false e]) (by rw [ev_dim, w, B_false (by rw [hb]; simp)])).1 c
  · rw [st]
    have z : ev (σ n) isTCO = 0 := by rw [H.opens, B_false e]
    have w1 : ev (σ n) (dim capwId) = 1 := by rw [ev_dim, w, B_true ⟨hb, e⟩]
    have := (cnt_step (reset := isTCO) (stp := dim capwId) (dest := 440) H.one hk (Or.inl z) (fun _ => Or.inr w1)).1
    have e2 : cntNext (σ n) isTCO (dim capwId) k = k + 1 := by unfold cntNext; rw [ite_eq_right (by rw [z]; norm_num), ite_eq_left w1]
    rw [e2] at this; exact this

/-! ### the tables that stay -/

theorem TextAt.kept {l j x : ℕ} {h : HD} {v : VH} (e1 : (headsOf l)[j]? = some h) (e2 : h.vh[x]? = some v) (ha : v.a = []) {g : Form} (hb : v.b = gateB g)
    (hg : ∀ e ∈ g, 0 < e.1 ∧ e.1 < 132) : S l j x n = S l j x (n - 1) := by
  rw [H.state l j x h e1 v e2]; exact stepSt_closed H.one _ _ ha hb (H.low g hg)

theorem TextAt.regs (p : ℕ) (hp : p < 3) : S 9 p 0 n = S 9 p 0 (n - 1) := by
  interval_cases p
  · exact H.kept (l := 9) (j := 0) (x := 0) (v := fileVH fun i => 761 + i) rfl rfl rfl (g := regGate) rfl (by decide)
  · exact H.kept (l := 9) (j := 1) (x := 0) (v := fileVH fun i => 793 + i) rfl rfl rfl (g := regGate) rfl (by decide)
  · exact H.kept (l := 9) (j := 2) (x := 0) (v := fileVH fun i => 825 + i) rfl rfl rfl (g := regGate) rfl (by decide)

theorem TextAt.ram (h x : ℕ) (hh : h < 16) (hx : x < 2) : S 13 h x n = S 13 h x (n - 1) ∧ S 15 h x n = S 15 h x (n - 1) := by
  constructor
  · refine H.kept (l := 13) (v := ramVH (fun i => 2922 + i) x) (tab_get 16 (fun h => ramHead h fun i => 2922 + i) h hh) (by interval_cases x <;> rfl) rfl
      (g := bif Nat.beq x 0 then isST0 ++ isSS0 else isST1 ++ isSS1) rfl ?_
    interval_cases x <;> decide
  · refine H.kept (l := 15) (v := ramVH (fun i => 2689 + i) x) (tab_get 16 (fun h => ramHead (16 + h) fun i => 2689 + i) h hh) (by interval_cases x <;> rfl) rfl
      (g := bif Nat.beq x 0 then isST0 ++ isSS0 else isST1 ++ isSS1) rfl ?_
    interval_cases x <;> decide

theorem TextAt.table {l j x : ℕ} {rw : ℕ → List Form} {sel : ℕ → ℕ → ℕ → List Form} {dest : ℕ → ℕ} (hh : (headsOf l)[j]? = some (tableHead rw sel dest)) (hx : x < 2) :
    S l j x n = S l j x (n - 1) := by
  have hv : (tableHead rw sel dest).vh[x]? = some (tblVH sel dest x) := by
    have : (tableHead rw sel dest).vh = tab 2 (tblVH sel dest) := rfl
    rw [this, tab_get 2 _ x hx]
  rw [H.state l j x _ hh _ hv]; exact tbl_step σ n sel dest x _

/-- no quotient digit is written -/
theorem TextAt.quo (j x : ℕ) (h3 : 3 ≤ j) (h7 : j < 7) (hx : x < 2) : S 9 j x n = S 9 j x (n - 1) := by
  have hg := heads9_get (d := 2 * (j - 3)) (by omega)
  rw [show 3 + 2 * (j - 3) / 2 = j by omega, show 2 * (j - 3) / 2 = j - 3 by omega] at hg
  rw [H.state 9 j x _ hg (quoVH (2 * (j - 3) + x)) (by rw [quoHead_eq]; interval_cases x <;> rfl)]
  have off : rowsOn σ n (quoHead (j - 3)).k = [] := by
    show rowsOn σ n [pick 0 isQD] = []
    unfold rowsOn
    have : ev (σ n) isQD = 0 := H.low _ (by decide)
    simp only [List.filter_cons, List.filter_nil, chv_pick H.one, this]; norm_num
  funext r c
  unfold stepSt
  rw [off, ite_eq_right (by simp), show (quoVH (2 * (j - 3) + x)).a = [] from rfl, ev_nil, fade_zero, one_mul]

/-- a row of the digit file stays, or holds the digit 0 -/
theorem TextAt.dig (j x : ℕ) (hj : j < 8) (hx : x < 2) (r : ℕ) : (∀ c, S 11 j x n r c = S 11 j x (n - 1) r c) ∨ ∀ c, S 11 j x n r c = bitRow 4 0 c := by
  rw [H.state 11 j x _ (heads11_get hj) (digVH (1 + j / 4) (2 * (j % 4) + x)) (by rw [digHead_eq]; interval_cases x <;> rfl)]
  by_cases h : r ∈ rowsOn σ n (digHead (1 + j / 4) (j % 4)).k ∧ 0 < ev (σ n) (digVH (1 + j / 4) (2 * (j % 4) + x)).b
  · right; intro c
    unfold stepSt; rw [ite_eq_left h]
    refine newRow_bits (m := 4) (ch := fun b => bitCh (2 + b) (pBD b)) H.one (fun _ _ => rfl) (fun i hi => ?_) c
    unfold bitCh
    rw [chv_now, ev_smul, H.low (pBD i) (by intro e he; unfold pBD dim at he; rw [List.mem_singleton.mp he]; exact ⟨by show 0 < 116 + i; omega, by show 116 + i < 132; omega⟩)]
    simp [B]
  · left; intro c
    unfold stepSt; rw [ite_eq_right h, show (digVH (1 + j / 4) (2 * (j % 4) + x)).a = [] from rfl, ev_nil, fade_zero, one_mul]

/-- a row of the text buffer stays, or is cleared, or holds eight bytes of the token -/
theorem TextAt.txtRow {b : Bool} (hb : ev (σ n) armed = B (b = true)) (x : ℕ) (hx : x < 2) (r : ℕ) :
    (∀ c, S 19 0 x n r c = S 19 0 x (n - 1) r c) ∨ (∀ c, S 19 0 x n r c = 0) ∨ ∀ c, S 19 0 x n r c = bitRow 64 (txt q / 2 ^ (64 * x) % 2 ^ 64) c := by
  rw [H.state 19 0 x textHead rfl (textVH x) (by rw [textHead_eq]; interval_cases x <;> rfl)]
  have w := H.caught hb
  have ea : ev (σ n) (textVH x).a = 238 * B (q = qOpen) := by show ev (σ n) (smul 238 isTCO) = _; rw [ev_smul, H.opens]; norm_num
  by_cases h : r ∈ rowsOn σ n textHead.k ∧ 0 < ev (σ n) (textVH x).b
  · right; right; intro c
    unfold stepSt; rw [ite_eq_left h]
    refine newRow_bits (m := 64) (ch := fun c => bitCh (2 + c) (dim (158 + 8 * (8 * x + c / 8) + c % 8))) H.one (fun _ _ => rfl) (fun i hi => ?_) c
    unfold bitCh
    rw [chv_now, ev_smul, show 158 + 8 * (8 * x + i / 8) + i % 8 = 158 + (64 * x + i) by omega, H.byteBit (64 * x + i) (by omega)]
    rw [show ((128 : ℤ) : ℚ) = 128 by norm_num]
    congr 1; apply B_congr
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]; simp [hi]
  · by_cases e : q = qOpen
    · right; left; intro c
      unfold stepSt; rw [ite_eq_right h, ea, B_true e]; norm_num [fade]
    · left; intro c
      unfold stepSt; rw [ite_eq_right h, ea, B_false e]; norm_num [fade]

/-! ### the states behind the token -/

omit H in
/-- a table of bits stays clean when every row stays, or is cleared, or becomes a row of bits -/
theorem clean_rows {S S' : St} (hS : Clean S) (h : ∀ r, r < 128 → (∀ c, S' r c = S r c) ∨ (∀ c, S' r c = 0) ∨ ∃ m a, ∀ c, S' r c = bitRow m a c) : Clean S' := by
  intro r hr
  rcases h r hr with e | e | ⟨m, a, e⟩
  · simp only [e]; exact hS r hr
  · exact Or.inl e
  · exact clean_bitRow (S := fun _ => S' r) (fun _ _ => Or.inr ⟨m, a, e⟩) 0 (by norm_num)

omit H in
theorem bitRow_one (a c : ℕ) : bitRow 1 a c = bitRow 1 (if a.testBit 0 then 1 else 0) c := by
  unfold bitRow rowOf
  by_cases h : c < 2
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    beta_reduce
    by_cases h1 : c - 2 < 1
    · rw [ite_eq_left h1, ite_eq_left h1, show c - 2 = 0 by omega]; cases a.testBit 0 <;> simp
    · rw [ite_eq_right h1, ite_eq_right h1]

omit H in
/-- the words of a text buffer whose rows hold the numbers `t x r` -/
theorem twoWords_of (t : ℕ → ℕ → ℕ) {x r : ℕ} (hx : x < 2) (h1 : 1 ≤ r) (h2 : r ≤ 80) (ht : t x r < 2 ^ 64) :
    twoWords (fun i => if 4 ≤ i ∧ i < 324 then BitVec.ofNat 32 (t (i / 2 % 2) (i / 4) / 2 ^ (32 * (i % 2))) else 0) (2 * r + x) = t x r := by
  unfold twoWords
  beta_reduce
  rw [ite_eq_left (by omega), ite_eq_left (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 2 * (2 * r + x) / 2 % 2 = x by omega, show 2 * (2 * r + x) / 4 = r by omega,
    show 2 * (2 * r + x) % 2 = 0 by omega, show (2 * (2 * r + x) + 1) / 2 % 2 = x by omega, show (2 * (2 * r + x) + 1) / 4 = r by omega, show (2 * (2 * r + x) + 1) % 2 = 1 by omega]
  norm_num
  omega

/-- **A token of the text keeps the states loaded**, for the same machine state, the same program and the same read-only data; only the text buffer may change.  The one condition: the counter of caught
tokens is at most 80 behind the token. -/
theorem TextAt.loaded {E : M.Env} {s : M.State} (L : Loaded E s (shiftS (n - 1) S))
    (hcap : (∀ c, S 3 0 0 n 0 c = 0) ∨ ∃ k, k ≤ 80 ∧ ∀ c, S 3 0 0 n 0 c = if c = 2 then 128 * (1 / 2) ^ k else 0) :
    ∃ text : ℕ → Word, Loaded { E with text := text } s (shiftS n S) := by
  have sh := shiftS_two n S
  have sp := shiftS_two (n - 1) S
  -- the flag of an open call
  obtain ⟨a1, a2, a3⟩ := H.arm
  obtain ⟨b, hb⟩ : ∃ b : Bool, (b = false ∧ ∀ c, S 1 5 0 n 0 c = 0) ∨ ∀ c, S 1 5 0 n 0 c = bitRow 1 (if b then 1 else 0) c := by
    by_cases e1 : q = qOpen
    · exact ⟨true, Or.inr (a1 e1)⟩
    by_cases e2 : q = qClose
    · exact ⟨false, Or.inr (a2 e2)⟩
    have := a3 e1 e2
    rcases L.arm with h | ⟨a, h⟩ <;> simp only [sp] at h
    · exact ⟨false, Or.inl ⟨rfl, fun c => by rw [this]; exact h c⟩⟩
    · exact ⟨a.testBit 0, Or.inr fun c => by rw [this, h c]; exact bitRow_one a c⟩
  have arm := H.armed_of hb
  -- the rows of the text buffer
  have key : ∀ x r, ∃ t : ℕ, x < 2 → 1 ≤ r → r ≤ 80 → t < 2 ^ 64 ∧ (((∀ c, S 19 0 x n r c = 0) ∧ t = 0) ∨ ∀ c, S 19 0 x n r c = bitRow 64 t c) := by
    intro x r
    by_cases h : x < 2 ∧ 1 ≤ r ∧ r ≤ 80
    · rcases H.txtRow arm x h.1 r with e | e | e
      · have two : ∀ i, twoWords E.text i < 2 ^ 64 := fun i => by
          unfold twoWords; have := (E.text (2 * i)).isLt; have := (E.text (2 * i + 1)).isLt; omega
        refine ⟨twoWords E.text (2 * r + x), fun _ _ _ => ⟨two _, ?_⟩⟩
        have := L.text x h.1 r h.2.1 h.2.2
        simp only [sp] at this
        exact this.imp (fun ⟨p, q⟩ => ⟨fun c => by rw [e]; exact p c, q⟩) fun p c => by rw [e]; exact p c
      · exact ⟨0, fun _ _ _ => ⟨by norm_num, Or.inl ⟨e, rfl⟩⟩⟩
      · exact ⟨_, fun _ _ _ => ⟨Nat.mod_lt _ (by norm_num), Or.inr e⟩⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose t ht using key
  -- the counter of instructions
  have cnt := cnt_still (reset := isJR) (stp := commitStep) (dest := 302) (S 1 1 0 (n - 1)) H.one (H.low isJR (by decide)) (H.low commitStep (by decide))
  have c1 : S 1 1 0 n = stepSt σ n [pick 0 isJR, pick 1 (neg isJR)] (cntVH isJR commitStep 302) (S 1 1 0 (n - 1)) := H.state 1 1 0 _ rfl _ rfl
  have pcT : S 1 0 0 n = S 1 0 0 (n - 1) :=
    H.kept (l := 1) (j := 0) (x := 0) (v := regVH 16 (fun i => pJ i ++ pR i) isJR fun i => 286 + i) rfl rfl rfl (g := isJR) rfl (by decide)
  have runT : S 1 4 0 n = S 1 4 0 (n - 1) :=
    H.kept (l := 1) (j := 4) (x := 0) (v := regVH 1 (fun _ => isGO) (isGO ++ isHALT) fun _ => 437) rfl rfl rfl (g := isGO ++ isHALT) rfl (by decide)
  have t5 : ∀ h, h < 16 → ∀ x, x < 2 → S 5 h x n = S 5 h x (n - 1) := fun h hh x hx =>
    H.table (l := 5) (rw := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) h)
      (sel := fun half k x => litsOf [wF 3] half ++ litsOf (row wF 0 3) k ++ litsOf [wF 10] x) (dest := fun b => 2918 + b) (tab_get 16 (fun h => romHead h fun b => 2918 + b) h hh) hx
  have t7 : ∀ h, h < 16 → ∀ x, x < 2 → S 7 h x n = S 7 h x (n - 1) := fun h hh x hx =>
    H.table (l := 7) (rw := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) (16 + h))
      (sel := fun half k x => litsOf [wF 3] half ++ litsOf (row wF 0 3) k ++ litsOf [wF 10] x) (dest := fun b => 562 + b) (tab_get 16 (fun h => romHead (16 + h) fun b => 562 + b) h hh) hx
  have t17 : ∀ h, h < 16 → ∀ x, x < 2 → S 17 h x n = S 17 h x (n - 1) := fun h hh x hx =>
    H.table (l := 17) (rw := fun p => litsOf (row EA 6 6) p ++ litsOf (row EA 13 4) h)
      (sel := fun half k x => litsOf [EA 5] half ++ litsOf (row EA 2 3) k ++ litsOf [EA 12] x) (dest := fun b => 2721 + b) (tab_get 16 _ h hh) hx
  refine ⟨fun i => if 4 ≤ i ∧ i < 324 then BitVec.ofNat 32 (t (i / 2 % 2) (i / 4) / 2 ^ (32 * (i % 2))) else 0, ?_⟩
  exact
    { arm := by
        simp only [sh]
        exact hb.imp (fun h => h.2) fun h => ⟨_, h⟩
      cap := by simpa only [sh] using hcap
      dig := fun j hj x hx r hr => by
        simp only [sh]
        rcases H.dig j x hj hx r with e | e
        · obtain ⟨a, h⟩ := L.dig j hj x hx r hr
          simp only [sp] at h
          exact ⟨a, fun c => by rw [e]; exact h c⟩
        · exact ⟨0, e⟩
      text := fun x hx r h1 h2 => by
        obtain ⟨lt, h⟩ := ht x r hx h1 h2
        simp only [sh, twoWords_of t hx h1 h2 lt]
        exact h
      text0 := fun i _ h => by
        show (if 4 ≤ i ∧ i < 324 then _ else (0 : Word)) = 0
        exact ite_eq_right (by omega)
      pc := fun c => by have := L.pc c; rw [sp] at this; rw [sh, pcT]; exact this
      cnt0 := fun c => by have := L.cnt0 c; rw [sp] at this; rw [sh, c1, cnt.1 c]; exact this
      cnt1 := Or.inl fun c => by rw [sh, c1]; exact cnt.2 c
      rom := fun h hh x hx r hr c => by
        have := L.rom h hh x hx r hr c
        simp only [sp] at this
        rw [← this]
        by_cases h16 : h < 16
        · rw [ite_eq_left h16, ite_eq_left h16, sh, t5 h h16 x hx]
        · rw [ite_eq_right h16, ite_eq_right h16, sh, t7 (h - 16) (by omega) x hx]
      reg := fun p hp => by have := L.reg p hp; rw [sp] at this; rw [sh, H.regs p hp]; exact this
      quo := by
        obtain ⟨g, a, h⟩ := L.quo
        refine ⟨g, a, fun d hd c => ?_⟩
        have := h d hd c
        rw [sp] at this
        rw [sh, H.quo (3 + d / 2) (d % 2) (by omega) (by omega) (by omega)]; exact this
      drom := fun h hh x hx r hr c => by have := L.drom h hh x hx r hr c; rw [sp] at this; rw [sh, t17 h hh x hx]; exact this
      ram1 := fun h hh x hx r hr => by have := L.ram1 h hh x hx r hr; rw [sp] at this; rw [sh, (H.ram h x hh hx).1]; exact this
      ram2 := fun h hh x hx r hr => by have := L.ram2 h hh x hx r hr; rw [sp] at this; rw [sh, (H.ram h x hh hx).2]; exact this
      clean := fun l j x hbt => by
        have prev := L.clean l j x hbt
        rw [sp] at prev
        rw [sh]
        rcases hbt with ⟨rfl, hj, rfl⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj, hx⟩ | ⟨hl, hj, hx⟩ | ⟨rfl, rfl, hx⟩
        · rcases hj with rfl | rfl | rfl
          · rw [pcT]; exact prev
          · rw [runT]; exact prev
          · have st : S 1 5 0 n = stepSt σ n [pick 0 (cst 1)] (regVH 1 (fun _ => isTCO) (isTCO ++ isTCC) (fun _ => 438)) (S 1 5 0 (n - 1)) := H.state 1 5 0 _ rfl _ rfl
            rw [st]
            refine clean_step (m := 1) (ch := fun i => bitCh (2 + i) isTCO) prev (ev_nil _) rfl (fun _ _ => rfl) H.one fun _ i _ => ?_
            obtain ⟨z, h1, h2⟩ := lit_B (q = qOpen)
            exact ⟨z, by unfold bitCh; rw [chv_now, ev_smul, H.opens, h1]; push_cast; ring, h2⟩
        · rcases hj with ⟨hj, rfl⟩ | ⟨h3, h7, hx⟩
          · rw [H.regs j hj]; exact prev
          · rw [H.quo j x h3 h7 hx]; exact prev
        · exact clean_rows prev fun r _ => (H.dig j x hj hx r).imp id fun e => Or.inr ⟨4, 0, e⟩
        · rcases hl with rfl | rfl
          · rw [(H.ram j x hj hx).1]; exact prev
          · rw [(H.ram j x hj hx).2]; exact prev
        · exact clean_rows prev fun r _ => (H.txtRow arm x hx r).imp id fun e => e.imp id fun e => ⟨64, _, e⟩ }

end

/-! ### a stretch of text -/

/-- no tool call is open after position `n`: its flag is off, or was never written -/
def Closed (S : States) (n : ℕ) : Prop := (∀ c, S 1 5 0 n 0 c = 0) ∨ ∀ c, S 1 5 0 n 0 c = bitRow 1 0 c

/-- in the text at the positions `p + 1` to `e` no tool call has more than 80 tokens: that many rows has the text buffer -/
def ShortCalls (ids : ℕ → ℕ) (p e : ℕ) : Prop :=
  ∀ a n, p < a → a < n → n ≤ e → ids a = qOpen → (∀ i, a < i → i ≤ n → ids i ≠ qOpen ∧ ids i ≠ qClose) → n ≤ a + 80

/-- where the text stands in a tool call: outside, or `n - a` tokens behind the one that opened it -/
def CallAt (ids : ℕ → ℕ) (S : States) (p n : ℕ) : Prop :=
  Closed S n ∨ ∃ a, p < a ∧ a ≤ n ∧ ids a = qOpen ∧ (∀ i, a < i → i ≤ n → ids i ≠ qOpen ∧ ids i ≠ qClose) ∧ (∀ c, S 1 5 0 n 0 c = bitRow 1 1 c) ∧ CntRow (S 3 0 0 n) (n - a)

/-- **Any text between two runs keeps the states loaded**: the same machine state, the same program, the same read-only data.  Only the text buffer may change, and no tool call may have more than 80
tokens. -/
theorem text_between {txt : ℕ → ℕ} {σ : Vals} {S : States} {ids : ℕ → ℕ} {p e : ℕ} (hp : 2 ≤ p) (H : ∀ n, p < n → n ≤ e → TextAt txt σ S n (ids n)) (calls : ShortCalls ids p e)
    (off : Closed S p) {E : M.Env} {s : M.State} (L : Loaded E s (shiftS p S)) (n : ℕ) (hn : p ≤ n) : n ≤ e →
    (∃ text : ℕ → Word, Loaded { E with text := text } s (shiftS n S)) ∧ CallAt ids S p n := by
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => ⟨⟨E.text, L⟩, Or.inl off⟩
  | succ n hn ih =>
    intro he
    obtain ⟨⟨text, L'⟩, C⟩ := ih (by omega)
    have h := H (n + 1) (by omega) he
    obtain ⟨a1, a2, a3⟩ := h.arm
    rw [Nat.add_sub_cancel] at a3
    -- the new flag and the new count
    have new : CallAt ids S p (n + 1) ∧ ((∀ c, S 3 0 0 (n + 1) 0 c = 0) ∨ ∃ k, k ≤ 80 ∧ ∀ c, S 3 0 0 (n + 1) 0 c = if c = 2 then 128 * (1 / 2) ^ k else 0) := by
      by_cases e1 : ids (n + 1) = qOpen
      · -- a call is opened here
        have arm := h.armed_of (b := true) (Or.inr (a1 e1))
        have c0 := (h.count arm).1 e1
        exact ⟨Or.inr ⟨n + 1, by omega, le_rfl, e1, fun i h1 h2 => absurd h2 (by omega), a1 e1, by rw [Nat.sub_self]; exact c0⟩, Or.inr ⟨0, by norm_num, c0⟩⟩
      -- the old count, when nothing is caught
      have keep : ev (σ (n + 1)) armed = B (false = true) → (∀ c, S 3 0 0 (n + 1) 0 c = 0) ∨ ∃ k, k ≤ 80 ∧ ∀ c, S 3 0 0 (n + 1) 0 c = if c = 2 then 128 * (1 / 2) ^ k else 0 := by
        intro arm
        have same := (h.count arm).2.1 e1 rfl
        rw [Nat.add_sub_cancel] at same
        have := L'.cap
        simp only [shiftS_two] at this
        simp only [same]; exact this
      by_cases e2 : ids (n + 1) = qClose
      · exact ⟨Or.inl (Or.inr (a2 e2)), keep (h.armed_of (b := false) (Or.inr (a2 e2)))⟩
      have same := a3 e1 e2
      rcases C with C | ⟨a, h1, h2, h3, h4, h5, h6⟩
      · have C' : Closed S (n + 1) := by unfold Closed; rw [same]; exact C
        exact ⟨Or.inl C', keep (h.armed_of (b := false) (C'.imp (fun x => ⟨rfl, x⟩) id))⟩
      · have arm := h.armed_of (b := true) (Or.inr fun c => by rw [same]; exact h5 c)
        have c1 := (h.count arm).2.2 e1 rfl (n - a) (by rw [Nat.add_sub_cancel]; exact h6)
        rw [show n - a + 1 = n + 1 - a by omega] at c1
        have h4' : ∀ i, a < i → i ≤ n + 1 → ids i ≠ qOpen ∧ ids i ≠ qClose := fun i x y => by
          by_cases hi : i ≤ n
          · exact h4 i x hi
          · obtain rfl : i = n + 1 := by omega
            exact ⟨e1, e2⟩
        have short := calls a (n + 1) h1 (by omega) he h3 h4'
        exact ⟨Or.inr ⟨a, h1, by omega, h3, h4', fun c => by rw [same]; exact h5 c, c1⟩, Or.inr ⟨n + 1 - a, by omega, c1⟩⟩
    obtain ⟨text', L''⟩ := h.loaded (E := { E with text := text }) (s := s) (by rw [Nat.add_sub_cancel]; exact L') new.2
    exact ⟨⟨text', L''⟩, new.1⟩

end Chip
