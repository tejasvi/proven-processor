/-
Chip.HeadsText: the text buffer over the positions of a run.  One key head with two value heads of 80 rows holds the text of a tool call; a row holds
the eight bytes of two words.  During a run nothing is written or cleared, because every token is a machine token.  A load whose address lies in
the buffer reads one of these words; the words that have no row read 0.
-/
import Chip.HeadsFront
import Chip.RomRead
import Chip.Counters

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- a value head whose write gate is closed and whose state does not fade keeps its state -/
theorem stepSt_keep {σ : Vals} {n : ℕ} {ks : List Ch} {h : VH} (S : St) (hb : ¬0 < ev (σ n) h.b) (ha : ev (σ n) h.a = 0) : stepSt σ n ks h S = S := by
  funext r c
  unfold stepSt
  rw [ite_eq_right (fun x => hb x.2), ha, fade_zero, one_mul]

/-- the value head of the text buffer -/
def textVH (x : ℕ) : VH :=
  ⟨refCh (cst 1) ++ tab 64 (fun c => bitCh (2 + c) (dim (158 + 8 * (8 * x + c / 8) + c % 8))), smul 238 isTCO, gateB (dim capwId),
    tab 64 fun c => (2 + c, smul 128 (andPre (litsOf [EA 3] x ++ litsOf [EA 2] (c / 32)))), tab 64 fun c => (2 + c, 2757 + c % 32, 128)⟩

/-- the query channels of the text buffer: row `r` for an address whose bits 4 to 10 are `r` and whose bits 11 to 15 say that it lies in the buffer -/
def textQ : List Ch := tab 80 fun i => pick (i + 1) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel))

theorem textHead_eq : textHead = ⟨textQ, tab 80 fun i => pick (i + 1) (capRow (i + 1)), [textVH 0, textVH 1]⟩ := rfl

/-- the bits of the lower and the upper word of a row -/
theorem twoWords_bit (words : ℕ → Word) (k : ℕ) {h i : ℕ} (hh : h < 2) (hi : i < 32) :
    (twoWords words k).testBit (32 * h + i) = (words (2 * k + h)).toNat.testBit i := by
  have a := (words (2 * k)).isLt
  unfold twoWords
  rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
  · rw [Nat.mul_zero, Nat.zero_add, Nat.add_comm, Nat.testBit_two_pow_mul_add _ a, ite_eq_left hi]; rfl
  · rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ a, ite_eq_right (by omega)]; congr 1; omega

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S)
include T

/-- at a machine token the buffer keeps its content -/
theorem text_step {n : ℕ} (hn : 3 ≤ n) (ha : Bool01 (σ n) armed) {x : ℕ} (hx : x < 2) : S 19 0 x n = S 19 0 x (n - 1) := by
  have h0 := T.one hn
  have hv : textHead.vh[x]? = some (textVH x) := by
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl
  rw [T.state n hn 19 0 x textHead rfl _ hv]
  apply stepSt_keep
  · show ¬0 < ev (σ n) (gateB (dim capwId))
    have ea : ev (σ n) armed = B (ev (σ n) armed = 1) := by rcases ha with h | h <;> rw [h] <;> simp [B]
    have e : σ n capwId = 0 := by
      rw [capw_val h0 (T.ff n hn 2) (t := False) (s := False) (by rw [T.text0 hn, B_false id]) ea (by rw [T.tco0 hn, B_false id])]
      exact B_false (by simp)
    rw [ev_gateB h0, ev_dim, e]; norm_num
  · show ev (σ n) (smul 238 isTCO) = 0
    rw [ev_smul, T.tco0 hn, mul_zero]

/-- during a run the buffer is the loaded one -/
theorem text_static (n : ℕ) (hn : 2 ≤ n) (ha : ∀ m, 3 ≤ m → m ≤ n → Bool01 (σ m) armed) {x : ℕ} (hx : x < 2) : S 19 0 x n = S 19 0 x 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [text_step T (by omega) (ha _ (by omega) le_rfl) hx, Nat.add_sub_cancel]; exact ih fun m a b => ha m a (by omega)

variable {E : M.Env} {s : M.State} (L : Loaded E s S) {n : ℕ} (hn : 3 ≤ n)
include L hn

/-- What the text buffer gives for any address: bit `i` of the word at the present address if bits 11 to 15 of the address say that it lies in the
buffer, else 0. -/
theorem text_val (hS : ∀ x, x < 2 → S 19 0 x n = S 19 0 x 2) {e : ℕ} (he : Bits (σ n) EA 32 e) {i : ℕ} (hi : i < 32) :
    ev (σ n) (tmem i) = B (e % 65536 / 2048 = 16 ∧ (E.text (e % 2048 / 4)).toNat.testBit i = true) := by
  have h0 := T.one hn
  -- the literals of a query row
  have ts : (∀ f ∈ tsel, Lit (ev (σ n) f)) ∧ (All (σ n) tsel ↔ e % 65536 / 2048 = 16) := by
    have a : Says (σ n) tsel (e.testBit 15 = true ∧ e / 2 ^ 11 % 2 ^ 4 = 0) := (Says.nots h0 he 11 4 (by norm_num)).cons (he 15 (by norm_num))
    refine ⟨a.lit, a.iff.trans ?_⟩
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]; norm_num
    constructor
    · rintro ⟨x, y⟩; omega
    · intro x; constructor <;> omega
  have q : ∀ r, r < 128 → (∀ f ∈ litsOf (row EA 4 7) r ++ tsel, Lit (ev (σ n) f)) ∧
      (All (σ n) (litsOf (row EA 4 7) r ++ tsel) ↔ e / 16 % 128 = r ∧ e % 65536 / 2048 = 16) := by
    intro r hr
    obtain ⟨a1, a2⟩ := lits_row h0 he 4 7 r (by norm_num) (by norm_num; omega)
    refine ⟨lits_append a1 ts.1, ?_⟩
    rw [all_append, a2, ts.2]; norm_num
  have rows : rowsOn (σ := σ) n textQ = if e % 65536 / 2048 = 16 ∧ 1 ≤ e / 16 % 128 ∧ e / 16 % 128 ≤ 80 then [e / 16 % 128] else [] := by
    unfold textQ
    by_cases hc : e % 65536 / 2048 = 16 ∧ 1 ≤ e / 16 % 128 ∧ e / 16 % 128 ≤ 80
    · rw [ite_eq_left hc]
      have := rowsOn_one (σ := σ) (n := n) (m := 80) (fun i => pick (i + 1) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel))) (fun i => i + 1)
        (fun i => ev (σ n) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel))) (fun _ _ => rfl) (fun i _ => chv_pick h0 _ _)
        (fun i hi' => (ev_andPre h0 _ (q (i + 1) (by omega)).1).1) (e / 16 % 128 - 1) (by omega)
        (fun i hi' => by rw [(ev_andPre h0 _ (q (i + 1) (by omega)).1).2, (q (i + 1) (by omega)).2]; constructor
                         · rintro ⟨x, _⟩; omega
                         · intro x; exact ⟨by omega, hc.1⟩)
      rw [this, show e / 16 % 128 - 1 + 1 = e / 16 % 128 by omega]
    · rw [ite_eq_right hc]
      exact rowsOn_none (fun i => pick (i + 1) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel))) (fun i => i + 1)
        (fun i => ev (σ n) (andPre (litsOf (row EA 4 7) (i + 1) ++ tsel))) (fun _ _ => rfl) (fun i _ => chv_pick h0 _ _)
        (fun i hi' => (ev_andPre h0 _ (q (i + 1) (by omega)).1).1)
        (fun i hi' => by rw [Ne, (ev_andPre h0 _ (q (i + 1) (by omega)).1).2, (q (i + 1) (by omega)).2]; rintro ⟨x, y⟩; exact hc ⟨y, by omega, by omega⟩)
  -- one value head
  have one : ∀ x, x < 2 → vhOut σ n textQ (textVH x) (S 19 0 x n) (2757 + i) =
      B ((e % 65536 / 2048 = 16 ∧ (E.text (e % 2048 / 4)).toNat.testBit i = true) ∧ e / 8 % 2 = x) := by
    intro x hx
    rw [vhOut_tab σ n 64 _ _ _ (fun c => smul 128 (andPre (litsOf [EA 3] x ++ litsOf [EA 2] (c / 32)))) (fun c => 2757 + c % 32) rfl rfl, rows, hS x hx]
    have gate : ∀ c, c < 64 → max (ev (σ n) (smul 128 (andPre (litsOf [EA 3] x ++ litsOf [EA 2] (c / 32))))) 0 = 128 * B (e / 8 % 2 = x ∧ e / 4 % 2 = c / 32) := by
      intro c hc
      obtain ⟨a1, a2⟩ := lits_row h0 he 3 1 x (by norm_num) (by norm_num; omega)
      obtain ⟨b1, b2⟩ := lits_row h0 he 2 1 (c / 32) (by norm_num) (by norm_num; omega)
      have hv := ev_andPre h0 (litsOf [EA 3] x ++ litsOf [EA 2] (c / 32)) (lits_append a1 b1)
      rw [ev_smul, show ((128 : ℤ) : ℚ) = 128 by norm_num, max_mul128 hv.1, B_congr hv.2]
      congr 1; apply B_congr
      show All (σ n) (litsOf (row EA 3 1) x ++ litsOf (row EA 2 1) (c / 32)) ↔ _
      rw [all_append, a2, b2]; norm_num
    by_cases hc : e % 65536 / 2048 = 16 ∧ 1 ≤ e / 16 % 128 ∧ e / 16 % 128 ≤ 80
    · rw [ite_eq_left hc]
      have hidx : 2 * (2 * (e / 16 % 128) + e / 8 % 2) + e / 4 % 2 = e % 2048 / 4 := by omega
      have hrow := L.text x hx (e / 16 % 128) hc.2.1 hc.2.2
      by_cases hxx : e / 8 % 2 = x
      · rw [Finset.sum_eq_single (32 * (e / 4 % 2) + i)]
        · rw [ite_eq_left (by omega), gate _ (by omega), B_true (p := e / 8 % 2 = x ∧ e / 4 % 2 = (32 * (e / 4 % 2) + i) / 32) ⟨hxx, by omega⟩]
          have hbit := twoWords_bit E.text (2 * (e / 16 % 128) + x) (h := e / 4 % 2) (i := i) (by omega) hi
          rw [show 2 * (2 * (e / 16 % 128) + x) + e / 4 % 2 = e % 2048 / 4 by omega] at hbit
          rcases hrow with ⟨z, w0⟩ | b
          · rw [readCol_empty _ _ _ (z 0)]
            rw [w0, Nat.zero_testBit] at hbit
            rw [B_false (by rintro ⟨⟨_, y⟩, _⟩; rw [← hbit] at y; simp at y)]; ring
          · rw [readCol_one _ _ _ (by rw [b 0, bitRow_const (by norm_num)]), b, bitRow_bit (by omega) (by omega),
              show 2 + (32 * (e / 4 % 2) + i) - 2 = 32 * (e / 4 % 2) + i by omega, hbit]
            have : B ((E.text (e % 2048 / 4)).toNat.testBit i = true) =
                B ((e % 65536 / 2048 = 16 ∧ (E.text (e % 2048 / 4)).toNat.testBit i = true) ∧ e / 8 % 2 = x) :=
              B_congr ⟨fun h => ⟨⟨hc.1, h⟩, hxx⟩, fun h => h.1.2⟩
            rw [this]; ring
        · intro c hc' hne
          have hcl := Finset.mem_range.mp hc'
          by_cases hd : 2757 + c % 32 = 2757 + i
          · rw [ite_eq_left hd, gate c hcl, B_false (by rintro ⟨_, y⟩; apply hne; omega)]; ring
          · rw [ite_eq_right hd]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [B_false (fun h => hxx h.2)]
        apply Finset.sum_eq_zero
        intro c hc'
        rw [gate c (Finset.mem_range.mp hc'), B_false (fun h => hxx h.1)]; simp
    · rw [ite_eq_right hc]
      -- no row: either another address, or a word without a row, and that is 0
      have z : ¬(e % 65536 / 2048 = 16 ∧ (E.text (e % 2048 / 4)).toNat.testBit i = true) := by
        rintro ⟨a, b⟩
        have : e % 2048 / 4 < 4 ∨ 324 ≤ e % 2048 / 4 := by
          by_contra hh; apply hc; exact ⟨a, by omega, by omega⟩
        rw [L.text0 _ (by omega) this] at b; simp at b
      rw [B_false (fun h => z h.1)]
      apply Finset.sum_eq_zero; intro c _; rw [readCol_nil]; simp
  unfold tmem
  rw [ev_dim, T.made n hn 19 (2757 + i) (show _ ∧ _ from ⟨by omega, by omega⟩)]
  have out : partOut σ n (headsOf 19) (fun j x => S 19 j x n) (2757 + i) =
      vhOut σ n textQ (textVH 0) (S 19 0 0 n) (2757 + i) + vhOut σ n textQ (textVH 1) (S 19 0 1 n) (2757 + i) := by
    show partOut σ n [textHead] _ _ = _
    unfold partOut
    simp only [numbered, List.sum_cons, List.sum_nil, add_zero]
    rw [textHead_eq, hdOut_two]
  rw [out, one 0 (by norm_num), one 1 (by norm_num)]
  by_cases hp : e % 65536 / 2048 = 16 ∧ (E.text (e % 2048 / 4)).toNat.testBit i = true
  · rcases (by omega : e / 8 % 2 = 0 ∨ e / 8 % 2 = 1) with h | h
    · rw [B_true ⟨hp, h⟩, B_false (by rintro ⟨_, y⟩; omega), B_true hp]; ring
    · rw [B_false (by rintro ⟨_, y⟩; omega), B_true ⟨hp, h⟩, B_true hp]; ring
  · rw [B_false (fun h => hp h.1), B_false (fun h => hp h.1), B_false hp]; ring

/-- a load from the text buffer reads the word at its address -/
theorem text_word (hS : ∀ x, x < 2 → S 19 0 x n = S 19 0 x 2) {e : ℕ} (he : Bits (σ n) EA 32 e) (h1 : 32768 ≤ e) (h2 : e < 34816) :
    Bits (σ n) tmem 32 (E.text ((e - 32768) / 4)).toNat := by
  intro i hi
  rw [text_val T L hn hS he hi, show e % 2048 / 4 = (e - 32768) / 4 by omega]
  exact B_congr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- for every address what is read are bits -/
theorem text_bool (hS : ∀ x, x < 2 → S 19 0 x n = S 19 0 x 2) {e : ℕ} (he : Bits (σ n) EA 32 e) : ∀ i, i < 32 → Bool01 (σ n) (tmem i) := by
  intro i hi
  unfold Bool01; rw [text_val T L hn hS he hi]
  by_cases hp : e % 65536 / 2048 = 16 ∧ (E.text (e % 2048 / 4)).toNat.testBit i = true
  · right; exact B_true hp
  · left; exact B_false hp

end

end Chip
