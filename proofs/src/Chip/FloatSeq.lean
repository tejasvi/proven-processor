/-
Chip.FloatSeq: for every arithmetic that follows the rules, results of all operations exist, head by head, part by part and position by position; so there are endless runs of the eleven
layers, the original layers and the sampler in the machine's arithmetic.
-/
import Chip.FloatRun
import Chip.Sampler

open scoped BigOperators

namespace Chip

open M (Tok)

/-! ### one head -/

section
variable (A : Arith)

/-- a result that is right to one part in 4,096 follows the clause on small numbers too -/
theorem low_of_near {A : Arith} {n v : ℚ} (h : ∃ y, n = A.rb y ∧ |y - v| ≤ |v| / 4096) (h0 : -(1 / 2 ^ 127) ≤ v) : ∃ y, n = A.rb y ∧ Low (v * (1 + 1 / 4096)) y := by
  obtain ⟨y, y1, y2⟩ := h
  refine ⟨y, y1, ?_⟩
  obtain ⟨a, b⟩ := abs_le.mp y2
  have p : (0 : ℚ) < 1 / 2 ^ 126 := by positivity
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv] at a b
    exact ⟨by linarith, le_trans (by linarith) (le_max_left _ _)⟩
  · rw [abs_of_nonpos hv] at a b
    exact ⟨by norm_num at h0 p ⊢; linarith, le_trans (by linarith) (le_max_right _ _)⟩

theorem normRule_exists (N : ℕ) (x : ℕ → ℚ) : ∃ nx, NormRule A N x nx := by
  obtain ⟨n, f, f0, f1, h⟩ := norm_all A N (fun _ => 0) x
  have each : ∀ k, k < N → ∃ y, n k = A.rb y ∧ |y - x k * f| ≤ |x k * f| / 4096 := fun k hk => by obtain ⟨y, y1, y2⟩ := h k hk; rw [add_zero, mul_one] at y2; exact ⟨y, y1, y2⟩
  exact ⟨n, fun _ => ⟨f, f0, f1, fun k hk _ => each k hk, fun k hk h0 _ => low_of_near (each k hk) h0⟩⟩

/-- every list of 3,968 numbers is a stream in two pieces -/
theorem mix_split (n : ℕ → ℚ) : mix n (fun k => n (k + 1408)) = n := by
  funext k; unfold mix
  by_cases h : k < 1408
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    show n (k - 1408 + 1408) = n k
    rw [Nat.sub_add_cancel (by omega)]

/-- the norm in front of a part, here with zeros in the original columns -/
theorem stream_norm_exists (x : Col) : ∃ nx : Col, StreamNorm A x nx := by
  obtain ⟨n, h⟩ := normRule_exists A 3968 (mix x fun _ => 0)
  exact ⟨n, fun _ => 0, fun k => n (k + 1408), fun _ => by norm_num, by rw [mix_split]; exact h⟩

/-- the state behind a position: the chosen row takes the value, every other one keeps its number, half of it, or nothing -/
def newState (K V : ℕ → ℚ) (a b : ℚ) (S : St) : St := fun r c => if K r = 128 ∧ 128 ≤ b then V c else fade a * S r c

theorem state_exists (K V : ℕ → ℚ) (a b : ℚ) (S : St) : StateRule K V a b S (newState K V a b S) where
  keep r c hr _ _ h := by
    have e : newState K V a b S r c = fade a * S r c := by
      unfold newState
      refine ite_eq_right ?_
      rintro ⟨k, hb⟩
      rcases h with h | h | ⟨r0, _, hne, h⟩
      · linarith
      · rw [h r hr] at k; norm_num at k
      · rw [h r hr, ite_eq_right hne] at k; norm_num at k
    rw [e]
    refine ⟨fun h => by rw [h]; simp [fade], fun h => ?_, fun h => by rw [h]; simp [fade]⟩
    have f : fade a = 1 / 2 := by rw [h]; unfold fade; norm_num
    rw [f, show 1 / 2 * S r c - S r c / 2 = 0 by ring, abs_zero]; positivity
  write r c hr _ _ hb hK _ _ _ := by
    unfold newState
    exact ite_eq_left ⟨by rw [hK r hr, ite_eq_left rfl], hb⟩
  low r c hr _ h0 h1 h := by
    have e : newState K V a b S r c = fade a * S r c := by
      unfold newState
      refine ite_eq_right ?_
      rintro ⟨k, hb⟩
      rcases h with h | h | ⟨r0, _, hne, h⟩
      · linarith
      · rw [h r hr] at k; norm_num at k
      · rw [h r hr, ite_eq_right hne] at k; norm_num at k
    rw [e]
    refine ⟨fun h => by rw [h]; simpa [fade] using low_self h0, fun h => ?_, fun h => by rw [h]; simp [fade]⟩
    have f : fade a = 1 / 2 := by rw [h]; unfold fade; norm_num
    rw [f]
    have p : (0 : ℚ) < 1 / 2 ^ 126 := by positivity
    rcases le_total 0 (S r c) with hv | hv
    · exact ⟨by linarith, le_trans (by norm_num; linarith) (le_max_left _ _)⟩
    · exact ⟨by linarith, le_trans (by linarith) (le_max_right _ _)⟩
  fresh r c hr _ hb hK _ _ := by
    unfold newState
    exact ite_eq_left ⟨by rw [hK r hr, ite_eq_left rfl], hb⟩

/-- a rational number close to `1 / √128` -/
def kappa : ℚ := 985 / 11144

/-- what is read: with a query of two rows a sixteenth of their sum, else the chosen row times a number close to `1 / √128` -/
def readOut (Q : ℕ → ℚ) (S : St) (c : ℕ) : ℚ :=
  if ∑ i ∈ Finset.range 128, Q i = 256 then A.rb ((∑ i ∈ Finset.range 128, Q i / 128 * S i c) / 16) else A.rb (kappa * ∑ i ∈ Finset.range 128, Q i / 128 * S i c)

/-- what is read with a query of two rows -/
theorem readOut_two {Q : ℕ → ℚ} (S : St) {r r' : ℕ} (hr : r < 128) (hr' : r' < 128) (hne : r ≠ r') (h : ∀ i, i < 128 → Q i = if i = r ∨ i = r' then 128 else 0) (c : ℕ) :
    readOut A Q S c = A.rb ((S r c + S r' c) / 16) := by
  have split : ∀ f : ℕ → ℚ, ∑ i ∈ Finset.range 128, (if i = r ∨ i = r' then f i else 0) = f r + f r' := by
    intro f
    have e : ∀ i, (if i = r ∨ i = r' then f i else 0) = (if i = r then f i else 0) + if i = r' then f i else 0 := by
      intro i
      by_cases a : i = r
      · subst a; simp [hne]
      · simp [a]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hr), ite_eq_left (Finset.mem_range.mpr hr')]
  have e' : ∑ i ∈ Finset.range 128, Q i = 256 := by
    rw [Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi), split fun _ => 128]; norm_num
  have e : ∑ i ∈ Finset.range 128, Q i / 128 * S i c = S r c + S r' c := by
    rw [← split fun i => S i c]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h i (Finset.mem_range.mp hi)]; split_ifs <;> simp
  unfold readOut
  rw [e', ite_eq_left rfl, e]

theorem read_exists (Q : ℕ → ℚ) (S : St) : ReadRule A Q S (readOut A Q S) where
  none h c _ := by
    have e : ∀ f : ℕ → ℚ, ∑ i ∈ Finset.range 128, Q i / 128 * f i = 0 := fun f =>
      Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.mp hi)]; simp
    have e' : ∑ i ∈ Finset.range 128, Q i = 0 := Finset.sum_eq_zero fun i hi => h i (Finset.mem_range.mp hi)
    unfold readOut
    rw [e', ite_eq_right (by norm_num), e, mul_zero, rb_zero]
  one r hr h := by
    refine ⟨kappa, by unfold kappa; norm_num, by unfold kappa; norm_num [abs_of_pos], fun c _ _ => ⟨kappa * S r c, ?_, ?_⟩⟩
    · have e' : ∑ i ∈ Finset.range 128, Q i = 128 := by
        rw [Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi), Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hr)]
      have e : ∑ i ∈ Finset.range 128, Q i / 128 * S i c = S r c := by
        rw [Finset.sum_congr rfl fun i hi => show Q i / 128 * S i c = if i = r then S i c else 0 by
          rw [h i (Finset.mem_range.mp hi)]; split_ifs <;> simp, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hr)]
      unfold readOut
      rw [e', ite_eq_right (by norm_num), e]
    · rw [sub_self, abs_zero]
      have : 0 < kappa := by unfold kappa; norm_num
      positivity
  two r r' hr hr' hne h c _ _ _ p q := ⟨(S r c + S r' c) / 16, readOut_two A S hr hr' hne h c, by rw [sub_self, abs_zero]; positivity⟩
  low r r' hr hr' hne h c _ z p _ := by
    refine ⟨S r c / 16, by rw [readOut_two A S hr hr' hne h c, z, add_zero], ?_⟩
    have p0 : (0 : ℚ) < 1 / 2 ^ 126 := by positivity
    rcases le_total 0 (S r c) with hv | hv
    · exact ⟨by linarith, le_trans (by norm_num; linarith) (le_max_left _ _)⟩
    · exact ⟨by linarith, le_trans (by linarith) (le_max_right _ _)⟩

/-- the number that a matrix gives at place `i`, when `f` gives the numbers of its stored rows -/
def rowVal (rs : List RRow) (f : RRow → ℚ) (i : ℕ) : ℚ :=
  match rs.find? fun r => Nat.beq r.i i with
  | none => 0
  | some r => f r

theorem rowVal_at {rs : List RRow} {f : RRow → ℚ} {P : RRow → ℚ → Prop} (h : ∀ r, P r (f r)) (i : ℕ) : AtRow rs i P (rowVal rs f i) := by
  unfold AtRow rowVal
  cases rs.find? fun r => Nat.beq r.i i with
  | none => rfl
  | some r => exact h r

/-- the numbers `c k` for the last four positions: `C` at this one, `old k` at the three before it -/
def Recent {β : Type} (old : ℕ → β) (C : β) (c : ℕ → β) : Prop := c 0 = C ∧ ∀ k, 1 ≤ k → k < 4 → c k = old k

theorem head_exists (nx : Col) (h : List RRow) (old : ℕ → RRow → ℚ) (T : ℕ → St) :
    ∃ (C : RRow → ℚ) (T' : ℕ → St) (f : ℕ → ℕ → ℚ), ∀ c, Recent old C c → HeadRun A nx c h T T' f := by
  let lin : RRow → ℚ := fun r => A.rb (termsOf nx r.es).sum
  let ch : RRow → ℚ := fun r =>
    A.silu16 (A.rb [val16 (r.taps.getD 0 0) * lin r, val16 (r.taps.getD 1 0) * old 1 r, val16 (r.taps.getD 2 0) * old 2 r, val16 (r.taps.getD 3 0) * old 3 r].sum)
  let Q := rowVal (kind 0 h) ch
  let K := rowVal (kind 1 h) ch
  let V : ℕ → ℕ → ℚ := fun w => rowVal (kind (2 + w) h) ch
  let z : ℕ → ℕ → ℚ := fun w => rowVal (kind (4 + w) h) lin
  let a : ℕ → ℚ := fun w => rowVal (kind (6 + w) h) lin 0
  let b : ℕ → ℚ := fun w => rowVal (kind (8 + w) h) lin 0
  let T' : ℕ → St := fun w => newState K (V w) (a w) (b w) (T w)
  choose y hy using fun w => normRule_exists A 128 (readOut A Q (T' w))
  refine ⟨lin, T', fun w i => A.rb (y w i * A.silu (z w i)), fun c ⟨c0, ck⟩ => ?_⟩
  have hl : ∀ r, Lin A nx r (lin r) := fun r => row_exists A _
  have hc : ∀ r, Chan A c r (ch r) := fun r => ⟨_, by rw [c0, ck 1 le_rfl (by norm_num), ck 2 (by norm_num) (by norm_num), ck 3 (by norm_num) (by norm_num)]; exact row_exists A _, rfl⟩
  exact ⟨fun t _ r _ => by rw [c0]; exact hl r, Q, K, fun i _ => rowVal_at hc i, fun i _ => rowVal_at hc i, fun w _ _ =>
    ⟨V w, z w, readOut A Q (T' w), y w, a w, b w, fun i _ => rowVal_at hc i, fun i _ => rowVal_at hl i, rowVal_at hl 0, rowVal_at hl 0, state_exists K (V w) (a w) (b w) (T w),
      read_exists A Q (T' w), hy w, fun i _ => one_exists A _⟩⟩

/-! ### one part -/

theorem att_exists (hs : List (List RRow)) (x : Col) (old : ℕ → ℕ → RRow → ℚ) (T : ℕ → ℕ → St) :
    ∃ (y : Col) (C : ℕ → RRow → ℚ) (T' : ℕ → ℕ → St), ∀ c, Recent old C c → AttRun A hs x y c T T' := by
  obtain ⟨nx, hn⟩ := stream_norm_exists A x
  choose C T' f hf using fun j => head_exists A nx (hs.getD j []) (fun k => old k j) (T j)
  let d : Col := fun s => A.rb (outTerms f s hs).sum
  refine ⟨fun s => A.rb (x s + d s), C, T', fun c ⟨c0, ck⟩ => ⟨nx, f, d, hn, fun j h hj => ?_, fun s _ => row_exists A _, fun s _ => pair_exists A _ _⟩⟩
  have := hf j (fun k => c k j) ⟨congrFun c0 j, fun k k1 k2 => congrFun (ck k k1 k2) j⟩
  rwa [List.getD_eq_getElem?_getD, hj] at this

theorem prods_exist (nx : Col) (units : List Raw) : ∃ ps, Prods A nx units ps := by
  induction units with
  | nil => exact ⟨[], trivial⟩
  | cons r rs ih =>
    obtain ⟨ps, h⟩ := ih
    exact ⟨A.rb (A.silu16 (A.rb (termsOf nx r.gate).sum) * A.rb (termsOf nx r.up).sum) :: ps, ⟨_, _, row_exists A _, row_exists A _, one_exists A _⟩, h⟩

theorem ff_exists (units : List Raw) (x : Col) : ∃ y, FFRun A units x y := by
  obtain ⟨nx, hn⟩ := stream_norm_exists A x
  obtain ⟨ps, hp⟩ := prods_exist A nx units
  exact ⟨fun s => A.rb (x s + A.rb (downTerms s units ps).sum), nx, ps, fun s => A.rb (downTerms s units ps).sum, hn, hp, fun s _ => row_exists A _, fun s _ => pair_exists A _ _⟩

/-! ### one position -/

/-- One position of the eleven layers: `X` the streams, `old` the remembered numbers of the three positions before (by position, part, key head and row), `C` those of this position, `T`, `T'` the
states before and behind. -/
structure Here (row : Col) (X : ℕ → Col) (old : ℕ → ℕ → ℕ → RRow → ℚ) (C : ℕ → ℕ → RRow → ℚ) (T T' : ℕ → ℕ → ℕ → St) : Prop where
  emb : ∀ s, s < 1408 → X 1 s = row s
  ff : ∀ l, 1 ≤ l → l % 2 = 0 → FFRun A (ff l) (X l) (X (l + 1))
  att : ∀ l, l % 2 = 1 → ∀ c, Recent (fun k => old k l) (C l) c → AttRun A (hd l) (X l) (X (l + 1)) c (T l) (T' l)

theorem here_exists (row : Col) (old : ℕ → ℕ → ℕ → RRow → ℚ) (T : ℕ → ℕ → ℕ → St) : ∃ X C T', Here A row X old C T T' := by
  choose yf hf using fun l => ff_exists A (Chip.ff l)
  choose ya C T' ha using fun l x => att_exists A (hd l) x (fun k => old k l) (T l)
  let X : ℕ → Col := fun l => Nat.rec row (fun l x => if l = 0 then row else if l % 2 = 0 then yf l x else ya l x) l
  have step : ∀ l, X (l + 1) = if l = 0 then row else if l % 2 = 0 then yf l (X l) else ya l (X l) := fun _ => rfl
  refine ⟨X, fun l => C l (X l), fun l => T' l (X l), fun s _ => rfl, fun l h1 h2 => ?_, fun l h2 c hc => ?_⟩
  · rw [step, ite_eq_right (by omega), ite_eq_left h2]; exact hf l (X l)
  · rw [step, ite_eq_right (by omega), ite_eq_right (by omega)]; exact ha l (X l) c hc

end

/-! ### all positions -/

/-- a sequence in which every member stands in a relation to the three before it -/
theorem exists_seq {α : Type} (R : ℕ → α → α → α → α → Prop) (h : ∀ n a b c, ∃ d, R n a b c d) (a b c : α) :
    ∃ f : ℕ → α, f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ ∀ n, R (n + 3) (f n) (f (n + 1)) (f (n + 2)) (f (n + 3)) := by
  choose g hg using h
  let F : ℕ → α × α × α := fun n => Nat.rec (a, b, c) (fun n p => (p.2.1, p.2.2, g (n + 3) p.1 p.2.1 p.2.2)) n
  have step : ∀ n, F (n + 1) = ((F n).2.1, (F n).2.2, g (n + 3) (F n).1 (F n).2.1 (F n).2.2) := fun _ => rfl
  have e1 : ∀ n, (F (n + 1)).1 = (F n).2.1 := fun n => by rw [step]
  have e2 : ∀ n, (F (n + 1)).2.1 = (F n).2.2 := fun n => by rw [step]
  refine ⟨fun n => (F n).1, rfl, rfl, rfl, fun n => ?_⟩
  show R (n + 3) (F n).1 (F (n + 1)).1 (F (n + 2)).1 (F (n + 3)).1
  rw [e1 n, show n + 2 = (n + 1) + 1 from rfl, e1 (n + 1), e2 n, show n + 3 = ((n + 1) + 1) + 1 from rfl, e1 (n + 1 + 1), e2 (n + 1)]
  have : (F (n + 1)).2.2 = g (n + 3) (F n).1 (F n).2.1 (F n).2.2 := by rw [step]
  rw [this]; exact hg _ _ _ _

/-- there is always a token that the sampler can take: the one with the greatest score -/
theorem can_take_exists (Sm : Sampler) {V : ℕ} (hV : 0 < V) (T0 : ℚ) (z : ℕ → ℚ) : ∃ t, CanTake Sm V T0 z t := by
  obtain ⟨t, ht, hm⟩ := Finset.exists_max_image (Finset.range V) z ⟨0, Finset.mem_range.mpr hV⟩
  exact ⟨t, Finset.mem_range.mp ht, Or.inr fun u hu => hm u (Finset.mem_range.mpr hu)⟩

/-- what one position of a run holds: the token's number, the streams, the remembered numbers and the states behind it -/
structure Place where
  id : ℕ
  X : ℕ → Col
  C : ℕ → ℕ → RRow → ℚ
  T : ℕ → ℕ → ℕ → St

/-- **Runs in the machine's arithmetic exist.**  Whatever stands before the start token (tokens `ids0`, streams `x0`, remembered numbers `c0`, states `T0`), for every arithmetic that follows the
rules, all original layers and every sampler there is an endless run from there: at every position from the start token `go` on the eleven layers follow the rules, and every next token is one
that the sampler can take from scores that follow the rules. -/
theorem rounded_exists (A : Arith) {txt : ℕ → ℕ} (W : TailQ txt) (Sm : Sampler) (go : ℕ) (ids0 : ℕ → ℕ) (x0 : ℕ → ℕ → Col) (c0 : Cache) (T0 : States) :
    ∃ (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (T : States), (∀ n, 3 ≤ n → FAt A (rowCol txt (ids n)) x c T n) ∧
      (∀ n, 3 ≤ n → ∃ sc, ScoresF A W (withText (x n 23)) sc ∧ CanTake Sm 478656 60 sc (ids (n + 1))) ∧ ids 3 = go ∧
      ∀ n, n < 3 → ids n = ids0 n ∧ x n = x0 n ∧ c n = c0 n ∧ ∀ l j w, T l j w n = T0 l j w n := by
  -- the relation between a position and the three before it
  let R : ℕ → Place → Place → Place → Place → Prop := fun n p q r t =>
    Here A (rowCol txt t.id) t.X (fun k => if k = 1 then r.C else if k = 2 then q.C else p.C) t.C r.T t.T ∧
      if n = 3 then t.id = go else ∃ sc, ScoresF A W (withText (r.X 23)) sc ∧ CanTake Sm 478656 60 sc t.id
  have hR : ∀ n p q r, ∃ t, R n p q r t := by
    intro n p q r
    obtain ⟨i, hi⟩ : ∃ i, if n = 3 then i = go else ∃ sc, ScoresF A W (withText (r.X 23)) sc ∧ CanTake Sm 478656 60 sc i := by
      by_cases h : n = 3
      · exact ⟨go, by rw [ite_eq_left h]⟩
      · obtain ⟨sc, h1⟩ := scores_exist A W (withText (r.X 23))
        obtain ⟨t, h2⟩ := can_take_exists Sm (V := 478656) (by norm_num) 60 sc
        exact ⟨t, by rw [ite_eq_right h]; exact ⟨sc, h1, h2⟩⟩
    obtain ⟨X, C, T', h⟩ := here_exists A (rowCol txt i) (fun k => if k = 1 then r.C else if k = 2 then q.C else p.C) r.T
    exact ⟨⟨i, X, C, T'⟩, h, hi⟩
  let P0 : ℕ → Place := fun n => ⟨ids0 n, x0 n, c0 n, fun l j w => T0 l j w n⟩
  obtain ⟨f, f0, f1, f2, hf⟩ := exists_seq R hR (P0 0) (P0 1) (P0 2)
  refine ⟨fun n => (f n).id, fun n => (f n).X, fun n => (f n).C, fun l j w n => (f n).T l j w, fun n hn => ?_, fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨h, _⟩ := hf m
    refine ⟨h.emb, fun l h1 _ h2 => h.ff l h1 h2, fun l _ h2 => ?_⟩
    refine h.att l h2 (fun k => (f (m + 3 - k)).C l) ⟨rfl, fun k k1 k2 => ?_⟩
    interval_cases k <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h := (hf (m + 1)).2
    rw [ite_eq_right (by omega)] at h
    exact h
  · have h := (hf 0).2
    rwa [ite_eq_left (by omega)] at h
  · have e : f n = P0 n := by interval_cases n <;> assumption
    show (f n).id = ids0 n ∧ (f n).X = x0 n ∧ (f n).C = c0 n ∧ ∀ l j w, (f n).T l j w = T0 l j w n
    rw [e]; exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

end Chip
