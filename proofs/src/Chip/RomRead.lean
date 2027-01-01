/-
Chip.RomRead: at every position the code memory gives the four bytes of the word at the present index, and the read-only data those of the word at
the present address.
-/
import Chip.Front

open scoped BigOperators

namespace Chip

open M (Tok Word)

theorem numbered_eq {α β : Type} (F : ℕ → α → β) (l : List α) (n : ℕ) : numbered F n l = (l.zipIdx n).map fun p => F p.2 p.1 := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => rw [numbered, ih]; simp

/-- the output of a part whose heads form a family -/
theorem partOut_tab (σ : Vals) (n m : ℕ) (f : ℕ → HD) (S : ℕ → ℕ → St) (v : ℕ) :
    partOut σ n (tab m f) S v = ∑ h ∈ Finset.range m, hdOut σ n (f h) (S h) v := by
  unfold partOut
  rw [tab_eq, numbered_eq, ← sum_map_range]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem tab_get {α : Type} (m : ℕ) (f : ℕ → α) (i : ℕ) (hi : i < m) : (tab m f)[i]? = some (f i) := by
  rw [tab_eq]; simp [hi]

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S)
include T

/-- the state of a read-only table never changes -/
theorem static_table {l j x : ℕ} {rw : ℕ → List Form} {sel : ℕ → ℕ → ℕ → List Form} {dest : ℕ → ℕ} (hh : (headsOf l)[j]? = some (tableHead rw sel dest))
    (hx : x < 2) (n : ℕ) (hn : 2 ≤ n) : S l j x n = S l j x 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hv : (tableHead rw sel dest).vh[x]? = some (tblVH sel dest x) := by
      have : (tableHead rw sel dest).vh = tab 2 (tblVH sel dest) := rfl
      rw [this, tab_get 2 _ x hx]
    have := T.state (n + 1) (by omega) l j x _ hh _ hv
    rw [this, show n + 1 - 1 = n by omega, ih]
    exact tbl_step σ (n + 1) sel dest x _

end

theorem all_two (σ : Val) (l m : List Form) {p q : Prop} (h1 : All σ l ↔ p) (h2 : All σ m ↔ q) : All σ (l ++ m) ↔ p ∧ q := by
  rw [all_append, h1, h2]

/-- the literals that choose a place in a table of words -/
theorem lits_row {σ : Val} (h0 : σ 0 = 1) {f : ℕ → Form} {n w : ℕ} (hw : Bits σ f n w) (lo k v : ℕ) (hk : lo + k ≤ n) (hv : v < 2 ^ k) :
    (∀ g ∈ litsOf (row f lo k) v, Lit (ev σ g)) ∧ (All σ (litsOf (row f lo k) v) ↔ w / 2 ^ lo % 2 ^ k = v) :=
  ⟨lit_litsOf σ h0 _ (by intro g hg; obtain ⟨t, ht, rfl⟩ := (mem_row _ _).mp hg; exact hw.bool (by omega)) v,
   all_litsOf σ h0 f w k lo v hv fun i hi => hw _ (by omega)⟩

theorem lits_append {σ : Val} {l m : List Form} (h1 : ∀ g ∈ l, Lit (ev σ g)) (h2 : ∀ g ∈ m, Lit (ev σ g)) : ∀ g ∈ l ++ m, Lit (ev σ g) := by
  intro g hg; rcases List.mem_append.mp hg with h | h
  · exact h1 g h
  · exact h2 g h

/-- one head of the code memory -/
theorem rom_head {σ : Vals} {n : ℕ} (h0 : σ n 0 = 1) {w : ℕ} (hw : Bits (σ n) wF 16 w) (hw16 : w < 65536) {h : ℕ} (hh : h < 32) {dest : ℕ → ℕ}
    {Sh : ℕ → St} {words : ℕ → Word} (hS : ∀ x, x < 2 → ∀ r, r < 128 → ∀ c, Sh x r c = tableRow words (2048 * h + 1024 * x) r c)
    (b : ℕ) (hb : b < 4) (hd : ∀ j, j < 4 → dest j = dest b → j = b) :
    hdOut σ n (romHead h dest) Sh (dest b) = if w / 2048 = h then (M.byte (words w) b : ℚ) / 256 else 0 := by
  have key := tbl_read (σ := σ) (n := n) (rw := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) h)
    (sel := fun half k x => litsOf [wF 3] half ++ litsOf (row wF 0 3) k ++ litsOf [wF 10] x) (dest := dest) (S := Sh) (words := words)
    (base := fun x => 2048 * h + 1024 * x) (hit := w / 2048 = h) (p := w / 16 % 64) (hf := w / 8 % 2) (k := w % 8) (x0 := w / 1024 % 2) h0
    (by omega) (by omega) (by omega) (by omega)
    (fun i hi => by
      obtain ⟨a1, a2⟩ := lits_row h0 hw 4 6 i (by norm_num) (by norm_num; omega)
      obtain ⟨b1, b2⟩ := lits_row h0 hw 11 5 h (by norm_num) (by norm_num; omega)
      refine ⟨lits_append a1 b1, ?_⟩
      rw [all_append, a2, b2]
      norm_num
      constructor
      · rintro ⟨x, y⟩; constructor <;> omega
      · rintro ⟨x, y⟩; constructor <;> omega)
    (fun a c x ha hc hx => by
      obtain ⟨a1, a2⟩ := lits_row h0 hw 3 1 a (by norm_num) (by norm_num; omega)
      obtain ⟨b1, b2⟩ := lits_row h0 hw 0 3 c (by norm_num) (by norm_num; omega)
      obtain ⟨c1, c2⟩ := lits_row h0 hw 10 1 x (by norm_num) (by norm_num; omega)
      refine ⟨lits_append (lits_append a1 b1) c1, ?_⟩
      show All (σ n) ((litsOf (row wF 3 1) a ++ litsOf (row wF 0 3) c) ++ litsOf (row wF 10 1) x) ↔ _
      rw [all_append, all_append, a2, b2, c2]
      norm_num
      constructor
      · rintro ⟨⟨x, y⟩, z⟩; exact ⟨by omega, by omega, by omega⟩
      · rintro ⟨x, y, z⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩)
    hS b hb hd
  refine key.trans ?_
  by_cases hq : w / 2048 = h
  · rw [ite_eq_left hq, ite_eq_left hq]
    have : 2048 * h + 1024 * (w / 1024 % 2) + 16 * (w / 16 % 64) + 8 * (w / 8 % 2) + w % 8 = w := by omega
    rw [this]
  · rw [ite_eq_right hq, ite_eq_right hq]

/-- one head of the read-only data; the word index is bits 2 to 16 of the address -/
theorem drom_head {σ : Vals} {n : ℕ} (h0 : σ n 0 = 1) {e : ℕ} (he : Bits (σ n) EA 32 e) {h : ℕ} (hh : h < 16)
    {Sh : ℕ → St} {words : ℕ → Word} (hS : ∀ x, x < 2 → ∀ r, r < 128 → ∀ c, Sh x r c = tableRow words (2048 * h + 1024 * x) r c)
    (b : ℕ) (hb : b < 4) :
    hdOut σ n (dromHead h) Sh (2721 + b) = if e / 8192 % 16 = h then (M.byte (words (e / 4 % 32768)) b : ℚ) / 256 else 0 := by
  have key := tbl_read (σ := σ) (n := n) (rw := fun p => litsOf (row EA 6 6) p ++ litsOf (row EA 13 4) h)
    (sel := fun half k x => litsOf [EA 5] half ++ litsOf (row EA 2 3) k ++ litsOf [EA 12] x) (dest := fun b => 2721 + b) (S := Sh) (words := words)
    (base := fun x => 2048 * h + 1024 * x) (hit := e / 8192 % 16 = h) (p := e / 64 % 64) (hf := e / 32 % 2) (k := e / 4 % 8) (x0 := e / 4096 % 2) h0
    (by omega) (by omega) (by omega) (by omega)
    (fun i hi => by
      obtain ⟨a1, a2⟩ := lits_row h0 he 6 6 i (by norm_num) (by norm_num; omega)
      obtain ⟨b1, b2⟩ := lits_row h0 he 13 4 h (by norm_num) (by norm_num; omega)
      refine ⟨lits_append a1 b1, ?_⟩
      rw [all_append, a2, b2]
      norm_num
      constructor
      · rintro ⟨x, y⟩; constructor <;> omega
      · rintro ⟨x, y⟩; constructor <;> omega)
    (fun a c x ha hc hx => by
      obtain ⟨a1, a2⟩ := lits_row h0 he 5 1 a (by norm_num) (by norm_num; omega)
      obtain ⟨b1, b2⟩ := lits_row h0 he 2 3 c (by norm_num) (by norm_num; omega)
      obtain ⟨c1, c2⟩ := lits_row h0 he 12 1 x (by norm_num) (by norm_num; omega)
      refine ⟨lits_append (lits_append a1 b1) c1, ?_⟩
      show All (σ n) ((litsOf (row EA 5 1) a ++ litsOf (row EA 2 3) c) ++ litsOf (row EA 12 1) x) ↔ _
      rw [all_append, all_append, a2, b2, c2]
      norm_num
      constructor
      · rintro ⟨⟨x, y⟩, z⟩; exact ⟨by omega, by omega, by omega⟩
      · rintro ⟨x, y, z⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩)
    hS b hb (fun j _ hj => by omega)
  refine key.trans ?_
  by_cases hq : e / 8192 % 16 = h
  · rw [ite_eq_left hq, ite_eq_left hq]
    have : 2048 * h + 1024 * (e / 4096 % 2) + 16 * (e / 64 % 64) + 8 * (e / 32 % 2) + e / 4 % 8 = e / 4 % 32768 := by omega
    rw [this]
  · rw [ite_eq_right hq, ite_eq_right hq]

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s : M.State} (L : Loaded E s S) {n : ℕ} (hn : 3 ≤ n)
include T L hn

/-- the four bytes of the instruction word at index `w` -/
theorem rom_bytes {w : ℕ} (hw : Bits (σ n) wF 16 w) (hw16 : w < 65536) (b : ℕ) (hb : b < 4) : ev (σ n) (romB b) = ((M.byte (E.rom w) b : ℕ) : ℚ) := by
  have h0 := T.one hn
  have st5 : ∀ h, h < 16 → ∀ x, x < 2 → S 5 h x n = S 5 h x 2 := fun h hh x hx =>
    static_table T (l := 5) (j := h) (rw := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) h)
      (sel := fun half k x => litsOf [wF 3] half ++ litsOf (row wF 0 3) k ++ litsOf [wF 10] x) (dest := fun b => 2918 + b) (tab_get 16 (fun h => romHead h fun b => 2918 + b) h hh) hx n (by omega)
  have st7 : ∀ h, h < 16 → ∀ x, x < 2 → S 7 h x n = S 7 h x 2 := fun h hh x hx =>
    static_table T (l := 7) (j := h) (rw := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) (16 + h))
      (sel := fun half k x => litsOf [wF 3] half ++ litsOf (row wF 0 3) k ++ litsOf [wF 10] x) (dest := fun b => 562 + b) (tab_get 16 (fun h => romHead (16 + h) fun b => 562 + b) h hh) hx n (by omega)
  have e5 : σ n (2918 + b) = ∑ h ∈ Finset.range 16, if w / 2048 = h then (M.byte (E.rom w) b : ℚ) / 256 else 0 := by
    rw [T.made n hn 5 (2918 + b) (show _ ∧ _ from ⟨by omega, by omega⟩), show headsOf 5 = tab 16 (fun h => romHead h fun b => 2918 + b) from rfl, partOut_tab]
    apply Finset.sum_congr rfl
    intro h hh
    have hh' := Finset.mem_range.mp hh
    exact rom_head h0 hw hw16 (by omega) (dest := fun b => 2918 + b) (fun x hx r hr c => by
      show S 5 h x n r c = _
      rw [st5 h hh' x hx]; have := L.rom h (by omega) x hx r hr c; rwa [ite_eq_left hh'] at this) b hb (fun j _ hj => by omega)
  have e7 : σ n (562 + b) = σ n (2918 + b) + ∑ h ∈ Finset.range 16, if w / 2048 = 16 + h then (M.byte (E.rom w) b : ℚ) / 256 else 0 := by
    rw [T.rom n hn b hb, show headsOf 7 = tab 16 (fun h => romHead (16 + h) fun b => 562 + b) from rfl, partOut_tab]
    congr 1
    apply Finset.sum_congr rfl
    intro h hh
    have hh' := Finset.mem_range.mp hh
    exact rom_head h0 hw hw16 (by omega) (dest := fun b => 562 + b) (fun x hx r hr c => by
      show S 7 h x n r c = _
      rw [st7 h hh' x hx]; have := L.rom (16 + h) (by omega) x hx r hr c
      rwa [ite_eq_right (by omega), show 16 + h - 16 = h by omega] at this) b hb (fun j _ hj => by omega)
  unfold romB
  rw [ev_smul, ev_dim, e7, e5]
  have hq : w / 2048 < 32 := by omega
  by_cases hlt : w / 2048 < 16
  · rw [Finset.sum_ite_eq (Finset.range 16) (w / 2048), ite_eq_left (Finset.mem_range.mpr hlt),
      Finset.sum_eq_zero (fun h _ => ite_eq_right (by omega))]
    push_cast; ring
  · rw [Finset.sum_eq_zero (s := Finset.range 16) (f := fun h => if w / 2048 = h then _ else _) (fun h hh => ite_eq_right (by have := Finset.mem_range.mp hh; omega)),
      Finset.sum_eq_single (w / 2048 - 16)]
    · rw [ite_eq_left (by omega)]; push_cast; ring
    · intro h _ hne; exact ite_eq_right (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- the four bytes of the read-only word at the present address -/
theorem drom_bytes {e : ℕ} (he : Bits (σ n) EA 32 e) (b : ℕ) (hb : b < 4) :
    ev (σ n) (dromB b) = ((M.byte (E.drom (e / 4 % 32768)) b : ℕ) : ℚ) := by
  have h0 := T.one hn
  have st : ∀ h, h < 16 → ∀ x, x < 2 → S 17 h x n = S 17 h x 2 := fun h hh x hx =>
    static_table T (l := 17) (j := h) (rw := fun p => litsOf (row EA 6 6) p ++ litsOf (row EA 13 4) h)
      (sel := fun half k x => litsOf [EA 5] half ++ litsOf (row EA 2 3) k ++ litsOf [EA 12] x) (dest := fun b => 2721 + b) (tab_get 16 _ h hh) hx n (by omega)
  unfold dromB
  rw [ev_smul, ev_dim, T.made n hn 17 (2721 + b) (show _ ∧ _ from ⟨by omega, by omega⟩), show headsOf 17 = tab 16 dromHead from rfl, partOut_tab]
  rw [Finset.sum_eq_single (e / 8192 % 16)]
  · rw [drom_head h0 he (by omega) (words := E.drom) (fun x hx r hr c => by
      show S 17 _ x n r c = _
      rw [st _ (by omega) x hx]; exact L.drom _ (by omega) x hx r hr c) b hb, ite_eq_left rfl]
    push_cast; ring
  · intro h hh hne
    have hh' := Finset.mem_range.mp hh
    rw [drom_head h0 he hh' (words := E.drom) (fun x hx r hr c => by
      show S 17 _ x n r c = _
      rw [st _ hh' x hx]; exact L.drom _ hh' x hx r hr c) b hb, ite_eq_right (Ne.symm hne)]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end

end Chip
