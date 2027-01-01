/-
Chip.Sharp: at every position of a run every gate, key and query of every attention head is sharp, said about the stored numbers and the streams alone.  So the short rules of `Net` (a chosen
row is overwritten, the chosen rows are added, the write gate is open or shut, the state keeps everything, half or nothing) are what the published layers compute in exact arithmetic, when
the tails of SiLU, sigmoid and softplus beyond 128 are taken as 0 (they are, in 16 and in 32 bits; see the rules in Chip.Arith).  The theorem speaks of every position before the last token.
-/
import Chip.AgainRun
import Chip.Strict

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- What it means that a key head of an attention part is sharp at position `n` (`x m`: the stream before the part at position `m`): every query is 128 or at most -128, and at most two rows are
read; every output gate is a whole multiple of 128, at most 128; the write gate is 128 or at most -128; the decay number is 0, 110 or 238 (factor 1, 1/2 or 0); and when the write gate
is open, every key is 128 or at most -128, at most one row is written, its two constants are 0 or 2^24, and its other numbers are whole multiples of 128, at most 128. -/
structure SharpAt (x : ℕ → Col) (n : ℕ) (g : List RRow) : Prop where
  query : ∀ r ∈ kind 0 g, chan x n r = 128 ∨ chan x n r ≤ -128
  two : (onR x n (kind 0 g)).length ≤ 2
  gate : ∀ w, w < 2 → ∀ r ∈ kind (4 + w) g, ∃ z : ℤ, rdot (x n) r.es = 128 * z ∧ z ≤ 1
  write : ∀ w, w < 2 → ∀ r ∈ kind (8 + w) g, rdot (x n) r.es = 128 ∨ rdot (x n) r.es ≤ -128
  decay : ∀ w, w < 2 → ∀ r ∈ kind (6 + w) g, rdot (x n) r.es = 0 ∨ rdot (x n) r.es = 110 ∨ rdot (x n) r.es = 238
  key : ∀ w, w < 2 → 0 < formR (x n) (kind (8 + w) g) 0 → (∀ r ∈ kind 1 g, chan x n r = 128 ∨ chan x n r ≤ -128) ∧ (onR x n (kind 1 g)).length ≤ 1
  value : ∀ w, w < 2 → 0 < formR (x n) (kind (8 + w) g) 0 → ∀ r ∈ kind (2 + w) g,
    (r.i < 2 → chan x n r = 0 ∨ chan x n r = 16777216) ∧ (2 ≤ r.i → ∃ z : ℤ, chan x n r = 128 * z ∧ z ≤ 1)

theorem forall₂_right {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : List.Forall₂ R as bs) {b : β} (hb : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction h with
  | nil => simp at hb
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨a, h2, h3⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ h2, h3⟩

/-- what is known of the named heads holds for the stored rows -/
theorem sharp_of_crisp {own slot : ℕ → ℕ} {x : ℕ → Col} {σ : Vals} {n : ℕ} (H : ∀ k, k < 4 → Agree own (x (n - k)) (σ (n - k))) {h : HD} (hs : small h = true) {g : List RRow}
    (hr : chkRows own slot (hdRows h) g = true) (hR : ReadCrisp σ n h) (hW : WriteCrisp σ n h) : SharpAt x n g := by
  have F := chkRows_sound hr
  obtain ⟨n0, n1, nv, no⟩ := kindN_hd h hs
  have H0 : Agree own (x n) (σ n) := by simpa using H 0 (by omega)
  have k0 := kind_ok F 0; rw [n0] at k0
  have k1 := kind_ok F 1; rw [n1] at k1
  -- the second value head may be missing
  have vh : ∀ w, w < 2 → (∃ v, h.vh[w]? = some v ∧ v ∈ h.vh) ∨ (h.vh.length = 1 ∧ w = 1) := by
    intro w hw
    have hl : h.vh.length = 1 ∨ h.vh.length = 2 := by
      have := hs; unfold small at this; simp only [Bool.or_eq_true] at this
      exact this.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    by_cases hw' : w < h.vh.length
    · exact Or.inl ⟨_, List.getElem?_eq_getElem hw', List.getElem_mem hw'⟩
    · right; omega
  -- a head without a second value head has no rows for it at all
  have none : h.vh.length = 1 → ∀ t, (t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9) → kind t g = [] := by
    intro h1 t ht
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp h1
    have e : kindN t (hdRows h) = [] := by
      unfold hdRows
      simp only [hv, numbered, List.flatten_cons, List.flatten_nil, List.append_nil, kindN_append]
      rw [kindN_other t _ (by intro n hn; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; show (0 : ℕ) ≠ t; omega),
        kindN_other t _ (by intro n hn; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; show (1 : ℕ) ≠ t; omega),
        (kindN_vh 0 (by norm_num) v).2.2.2.2.2 t (Or.inr ⟨1, by norm_num, by norm_num, by omega⟩)]; rfl
    have := kind_ok F t
    rw [e] at this
    exact List.forall₂_nil_left_iff.mp this
  have gateOf : ∀ w v, w < 2 → h.vh[w]? = some v → formR (x n) (kind (8 + w) g) 0 = ev (σ n) v.b := by
    intro w v hw hv
    have k8 := kind_ok F (8 + w)
    rw [nv w v hv _ (by omega), (kindN_vh w hw v).2.2.2.1] at k8
    exact formR_eq H0 (by omega) (zs := [(0, v.b)]) k8 0
  have shut : h.vh.length = 1 → formR (x n) (kind 9 g) 0 = 0 := fun h1 => by rw [none h1 9 (by omega)]; rfl
  refine ⟨fun r hr' => ?_, ?_, fun w hw r hr' => ?_, fun w hw r hr' => ?_, fun w hw r hr' => ?_, fun w hw hb => ⟨fun r hr' => ?_, ?_⟩, fun w hw hb r hr' => ?_⟩
  · obtain ⟨m, hm, a⟩ := forall₂_right k0 hr'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    rw [chan_eq H (by omega) a]; exact hR.query c hc
  · rw [onR_eq H (by omega) k0]; exact hR.two
  · rcases vh w hw with ⟨v, hv, hm⟩ | ⟨h1, rfl⟩
    · have k4 := kind_ok F (4 + w)
      rw [nv w v hv _ (by omega), (kindN_vh w hw v).2.1] at k4
      obtain ⟨m, hm', a⟩ := forall₂_right k4 hr'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm'
      rw [H0 _ _ (a.form (by show 4 + w < 10; omega))]; exact hR.gates v hm p hp
    · rw [none h1 (4 + 1) (by omega)] at hr'; simp at hr'
  · rcases vh w hw with ⟨v, hv, hm⟩ | ⟨h1, rfl⟩
    · have k8 := kind_ok F (8 + w)
      rw [nv w v hv _ (by omega), (kindN_vh w hw v).2.2.2.1] at k8
      obtain ⟨m, hm', a⟩ := forall₂_right k8 hr'
      rw [List.mem_singleton.mp hm'] at a
      rw [H0 _ _ (a.form (by show 8 + w < 10; omega))]; exact hW.write v hm
    · rw [none h1 (8 + 1) (by omega)] at hr'; simp at hr'
  · rcases vh w hw with ⟨v, hv, hm⟩ | ⟨h1, rfl⟩
    · have k6 := kind_ok F (6 + w)
      rw [nv w v hv _ (by omega), (kindN_vh w hw v).2.2.1] at k6
      obtain ⟨m, hm', a⟩ := forall₂_right k6 hr'
      rw [List.mem_singleton.mp hm'] at a
      rw [H0 _ _ (a.form (by show 6 + w < 10; omega))]; exact hW.decay v hm
    · rw [none h1 (6 + 1) (by omega)] at hr'; simp at hr'
  · rcases vh w hw with ⟨v, hv, hm⟩ | ⟨h1, rfl⟩
    · obtain ⟨m, hm', a⟩ := forall₂_right k1 hr'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm'
      rw [chan_eq H (by omega) a]
      exact (hW.key v hm (by rw [← gateOf w v hw hv]; exact hb)).1 c hc
    · rw [shut h1] at hb; exact absurd hb (lt_irrefl _)
  · rcases vh w hw with ⟨v, hv, hm⟩ | ⟨h1, rfl⟩
    · rw [onR_eq H (by omega) k1]; exact (hW.key v hm (by rw [← gateOf w v hw hv]; exact hb)).2
    · rw [shut h1] at hb; exact absurd hb (lt_irrefl _)
  · rcases vh w hw with ⟨v, hv, hm⟩ | ⟨h1, rfl⟩
    · have k2 := kind_ok F (2 + w)
      rw [nv w v hv _ (by omega), (kindN_vh w hw v).1] at k2
      obtain ⟨m, hm', a⟩ := forall₂_right k2 hr'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm'
      have ei : r.i = c.i := a.i
      rw [chan_eq H (by omega) a, ei]
      exact hW.value v hm (by rw [← gateOf w v hw hv]; exact hb) c hc
    · rw [shut h1] at hb; exact absurd hb (lt_irrefl _)

/-- only the last four positions matter -/
theorem SharpAt.congr {x x' : ℕ → Col} {n : ℕ} {g : List RRow} (H : SharpAt x n g) (h : ∀ k, k < 4 → x (n - k) = x' (n - k)) : SharpAt x' n g := by
  have h0 : x n = x' n := by simpa using h 0 (by omega)
  have c := fun r => chan_congr h r
  have o := fun rs => onR_congr h rs
  constructor
  · intro r hr; rw [← c]; exact H.query r hr
  · rw [← o]; exact H.two
  · intro w hw r hr; rw [← h0]; exact H.gate w hw r hr
  · intro w hw r hr; rw [← h0]; exact H.write w hw r hr
  · intro w hw r hr; rw [← h0]; exact H.decay w hw r hr
  · intro w hw hb
    rw [← h0] at hb
    obtain ⟨a, b⟩ := H.key w hw hb
    exact ⟨fun r hr => by rw [← c]; exact a r hr, by rw [← o]; exact b⟩
  · intro w hw hb r hr
    rw [← h0] at hb
    rw [← c]; exact H.value w hw hb r hr

/-- **At every position of a run of the main theorem every head is sharp**, from the start token up to the last token of the records. -/
theorem model_sharp {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Greedily W N ids x S) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
    {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s) (hN : 3 + l.length ≤ N) :
    ∀ n, 3 ≤ n → n < 3 + l.length → ∀ k, k < 22 → k % 2 = 1 → ∀ g ∈ hd k, SharpAt (fun m => x m k) n g := by
  intro n h3 h4 k k1 k2 g hg
  have F := forced R L go ha (w := l) (fun tok σ S' T L' G => (run_right T L' (G (3 + l.length)) ha hn h le_rfl).1) (3 + l.length) (by omega) hN le_rfl
  obtain ⟨tok, ids', x', S', N', hrow, hbef, old, T, L', G, tk, _, _⟩ := endless_net R L go ha (p := 3 + l.length) (by omega) hN F.1 ⟨M.fNT, 0⟩ (by decide)
  have st : ∀ m, 3 ≤ m → m ≤ n → Site (sigN x' m) := fun m m1 m2 => site_of_run T L' (G (3 + l.length)) L'.cap ha hn h le_rfl m m1 (by omega)
  have hbd := (inside_run T L' (G (3 + l.length)) ha hn h le_rfl n h3 h4).fam11
  have A : ∀ j, j < 4 → Agree (T0.own k) ((fun m => x' m k) (n - j)) (sigN x' (n - j)) := fun j hj => net_agree data_ok N' hrow hbef (n - j) k (by omega) (by omega)
  obtain ⟨m, hm, c⟩ := forall₂_right (data_ok.heads k (by omega) k2) hg
  obtain ⟨cr, cw⟩ := crisp_all T h3 st hbd k m hm
  have key := sharp_of_crisp (x := fun m => x' m k) A (heads_small data_ok (by omega) k2 m hm) c cr cw
  exact key.congr fun j _ => by show x' (n - j) k = x (n - j) k; rw [(old (n - j) (by omega)).2.1]

end Chip
