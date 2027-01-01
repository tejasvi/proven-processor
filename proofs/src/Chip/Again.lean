/-
Chip.Again: the states that a run leaves behind are loaded states.  So a later start token begins a new run from them.
-/
import Chip.Site

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the states counted from position `p` on: what stands after position `p` is now called position 2 -/
def shiftS (p : ℕ) (S : States) : States := fun l j x n => S l j x (n + p - 2)
theorem shiftS_two (p : ℕ) (S : States) (l j x : ℕ) : shiftS p S l j x 2 = S l j x p := by unfold shiftS; congr 1; omega

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S)
include T

/-- the second row of the counter of instructions: its constant, or nothing behind a jump -/
theorem cnt1_row {n : ℕ} (hn : 3 ≤ n) : (∀ c, S 1 1 0 n 1 c = if c < 2 then 16777216 else 0) ∨ ∀ c, S 1 1 0 n 1 c = 0 := by
  have h0 := T.one hn
  have st := T.state n hn 1 1 0 _ rfl _ rfl
  have ejr := T.jr hn
  have ecm := T.commit hn
  have b01 : ∀ {f : Form} {p : Prop} [Decidable p], ev (σ n) f = B p → Bool01 (σ n) f := by
    intro f p _ h; unfold Bool01; rw [h]; by_cases hp : p
    · right; exact B_true hp
    · left; exact B_false hp
  have ha : (0 : ℚ) < ev (σ n) (cntVH isJR commitStep 302).b := by show 0 < ev (σ n) always; unfold always; rw [ev_cst _ h0]; norm_num
  have hd : ev (σ n) (cntVH isJR commitStep 302).a = 110 * ev (σ n) commitStep + 238 * ev (σ n) isJR := by
    show ev (σ n) (smul 110 commitStep ++ smul 238 isJR) = _; rw [ev_append, ev_smul, ev_smul]; push_cast; ring
  by_cases h : Tok.jr (tok n)
  · right
    intro c
    have e1 : ev (σ n) isJR = 1 := by rw [ejr, B_true h]
    rw [st]
    show stepSt σ n [pick 0 isJR, pick 1 (neg isJR)] (cntVH isJR commitStep 302) (S 1 1 0 (n - 1)) 1 c = 0
    unfold stepSt
    rw [cnt_keys h0 (b01 ejr), ite_eq_left e1, ite_eq_right (by simp), hd, e1]
    have : fade (110 * ev (σ n) commitStep + 238 * 1) = 0 := by
      rcases b01 ecm with s | s <;> rw [s] <;> norm_num [fade]
    rw [this, zero_mul]
  · left
    intro c
    have e0 : ev (σ n) isJR = 0 := by rw [ejr, B_false h]
    rw [st]
    show stepSt σ n [pick 0 isJR, pick 1 (neg isJR)] (cntVH isJR commitStep 302) (S 1 1 0 (n - 1)) 1 c = _
    unfold stepSt
    rw [cnt_keys h0 (b01 ejr), ite_eq_right (c := ev (σ n) isJR = 1) (by rw [e0]; norm_num), ite_eq_left (c := 1 ∈ [1] ∧ _) ⟨by simp, ha⟩]
    show newRow σ n (refCh (neg isJR) ++ [bitCh 2 isJR]) c = _
    rw [cnt_new h0 (b01 ejr), e0]
    by_cases h2 : c < 2
    · rw [ite_eq_left h2, ite_eq_left h2]; norm_num
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : c = 2
      · rw [ite_eq_left h3]; norm_num
      · rw [ite_eq_right h3]

variable {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
include L

/-- The states after position `n` are loaded states for the machine state `s`, when they hold its registers, its memory and its program counter, and the other tables are still those of the
start. -/
theorem Loaded.again {n : ℕ} (hn : 3 ≤ n) {s : M.State} (pc : ∀ c, S 1 0 0 n 0 c = bitRow 16 s.anchor c) (cnt : CntRow (S 1 1 0 n) s.n)
    (arm : (∀ c, S 1 5 0 n 0 c = 0) ∨ ∃ a, ∀ c, S 1 5 0 n 0 c = bitRow 1 a c) (reg : ∀ p, p < 3 → RegRows (S 9 p 0 n) s.reg)
    (ram1 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x n) r (s.ram (ramIdx h x r)))
    (ram2 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 15 h x n) r (s.ram (ramIdx (16 + h) x r)))
    (R : Rest S n) (clean : ∀ l j x, BitTable l j x → Clean (S l j x n)) : Loaded E s (shiftS n S) := by
  have st5 : ∀ h, h < 16 → ∀ x, x < 2 → S 5 h x n = S 5 h x 2 := fun h hh x hx =>
    static_table T (l := 5) (j := h) (rw := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) h)
      (sel := fun half k x => litsOf [wF 3] half ++ litsOf (row wF 0 3) k ++ litsOf [wF 10] x) (dest := fun b => 2918 + b) (tab_get 16 (fun h => romHead h fun b => 2918 + b) h hh) hx n (by omega)
  have st7 : ∀ h, h < 16 → ∀ x, x < 2 → S 7 h x n = S 7 h x 2 := fun h hh x hx =>
    static_table T (l := 7) (j := h) (rw := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) (16 + h))
      (sel := fun half k x => litsOf [wF 3] half ++ litsOf (row wF 0 3) k ++ litsOf [wF 10] x) (dest := fun b => 562 + b) (tab_get 16 (fun h => romHead (16 + h) fun b => 562 + b) h hh) hx n (by omega)
  have st17 : ∀ h, h < 16 → ∀ x, x < 2 → S 17 h x n = S 17 h x 2 := fun h hh x hx =>
    static_table T (l := 17) (j := h) (rw := fun p => litsOf (row EA 6 6) p ++ litsOf (row EA 13 4) h)
      (sel := fun half k x => litsOf [EA 5] half ++ litsOf (row EA 2 3) k ++ litsOf [EA 12] x) (dest := fun b => 2721 + b) (tab_get 16 _ h hh) hx n (by omega)
  have sh := shiftS_two n S
  exact
    { arm := by simpa only [sh] using arm
      cap := by
        have c := (cap_state T L n (by omega)).1
        simp only [sh, c]; exact L.cap
      dig := fun j hj x hx r hr => by rw [sh, R.dig j hj x hx]; exact L.dig j hj x hx r hr
      text := fun x hx r h1 h2 => by rw [sh, R.txt x hx]; exact L.text x hx r h1 h2
      text0 := L.text0
      pc := fun c => by rw [sh]; exact pc c
      cnt0 := fun c => by rw [sh]; exact cnt c
      cnt1 := by simpa only [sh] using cnt1_row T hn
      rom := fun h hh x hx r hr c => by
        rw [← L.rom h hh x hx r hr c]
        by_cases h16 : h < 16
        · rw [ite_eq_left h16, ite_eq_left h16, sh, st5 h h16 x hx]
        · rw [ite_eq_right h16, ite_eq_right h16, sh, st7 (h - 16) (by omega) x hx]
      reg := fun p hp => by rw [sh]; exact reg p hp
      quo := by
        obtain ⟨g, a, b⟩ := R.quo
        exact ⟨g, a, fun d hd c => by rw [sh]; exact b d hd c⟩
      drom := fun h hh x hx r hr c => by rw [sh, st17 h hh x hx]; exact L.drom h hh x hx r hr c
      ram1 := fun h hh x hx r hr => by rw [sh]; exact ram1 h hh x hx r hr
      ram2 := fun h hh x hx r hr => by rw [sh]; exact ram2 h hh x hx r hr
      clean := fun l j x hb => by rw [sh]; exact clean l j x hb }

/-- at any place of a run the states are loaded states for the machine state that they hold -/
theorem Inv.loaded {n : ℕ} {s : M.State} {j : ℕ} (I : Inv E tok σ S n s j) (clean : ∀ l j x, BitTable l j x → Clean (S l j x n)) : Loaded E s (shiftS n S) :=
  Loaded.again T L I.pos I.ctrl.pcRow I.ctrl.cntRow I.ctrl.armRow I.regs I.ram1 I.ram2 I.rest clean

end

end Chip
