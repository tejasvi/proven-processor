/-
Chip.LibSeq: runs of a library exist.  For every library, all original layers and every sampler, and from every start whose states are finite 32-bit numbers, there is an endless run: every operation has a result, head by head, part
by part, position by position.  The run that is built here adds from left to right and rounds to the nearest number.  The states a loader writes are such a start.
-/
import Chip.LibRun

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### one operation -/

/-- a sum can always be computed: from left to right, with every addition rounded to the nearest 32-bit number (`sumLeft`) -/
theorem libRow_some (ts : List ℚ) : ∃ out, LibRow ts out := ⟨_, libRow_exists ts⟩

section
variable (L : Lib)

/-- the norm in front of a part, whatever stands in the original columns -/
theorem libNorm_stream_exists (o : ℕ → ℚ) (x : Col) : ∃ (nx : Col) (no : ℕ → ℚ), LibNorm L 3968 (mix x o) (mix nx no) := by
  obtain ⟨n, h⟩ := libNorm_exists L 3968 (mix x o)
  exact ⟨n, fun k => n (k + 1408), by rw [mix_split]; exact h⟩

theorem libHead_exists (nx : Col) (h : List RRow) (old : ℕ → RRow → ℚ) (T : ℕ → St) (hT : ∀ w r c, r < 128 → c < 128 → Finite32 (T w r c)) :
    ∃ (C : RRow → ℚ) (T' : ℕ → St) (f : ℕ → ℕ → ℚ), (∀ w r c, r < 128 → c < 128 → Finite32 (T' w r c)) ∧ ∀ c, Recent old C c → LibHead L nx c h T T' f := by
  choose lin hl using fun r : RRow => libRow_some (termsOf nx r.es)
  choose cv hv using fun r : RRow =>
    libRow_some [val16 (r.taps.getD 0 0) * lin r, val16 (r.taps.getD 1 0) * old 1 r, val16 (r.taps.getD 2 0) * old 2 r, val16 (r.taps.getD 3 0) * old 3 r]
  let ch : RRow → ℚ := fun r => L.silu16 (cv r)
  let Q := rowVal (kind 0 h) ch
  let K := rowVal (kind 1 h) ch
  let V : ℕ → ℕ → ℚ := fun w => rowVal (kind (2 + w) h) ch
  let z : ℕ → ℕ → ℚ := fun w => rowVal (kind (4 + w) h) lin
  let a : ℕ → ℚ := fun w => rowVal (kind (6 + w) h) lin 0
  let b : ℕ → ℚ := fun w => rowVal (kind (8 + w) h) lin 0
  choose T' o hs hs' using fun w => libStep_exists L Q K (V w) (a w) (b w) (T w) (hT w)
  choose y hy using fun w => libNormIn_exists L 128 (fun _ => 1) (o w)
  choose f hf using fun w i => libRow_some [y w i * L.silu (z w i)]
  refine ⟨lin, T', f, hs', fun c ⟨c0, ck⟩ => ?_⟩
  have hc : ∀ r, LibChan L c r (ch r) := fun r => ⟨cv r, by rw [c0, ck 1 le_rfl (by norm_num), ck 2 (by norm_num) (by norm_num), ck 3 (by norm_num) (by norm_num)]; exact hv r, rfl⟩
  exact ⟨fun t _ r _ => by rw [c0]; exact hl r, Q, K, fun i _ => rowVal_at hc i, fun i _ => rowVal_at hc i, fun w _ _ =>
    ⟨V w, z w, o w, y w, a w, b w, ⟨fun i _ => rowVal_at hc i, fun i _ => rowVal_at hl i, rowVal_at hl 0, rowVal_at hl 0, hs w, hy w, fun i _ => hf w i⟩⟩⟩

/-! ### one part -/

theorem libAtt_exists (hs : List (List RRow)) (o : ℕ → ℚ) (x : Col) (old : ℕ → ℕ → RRow → ℚ) (T : ℕ → ℕ → St) (hT : ∀ j w r c, r < 128 → c < 128 → Finite32 (T j w r c)) :
    ∃ (y : Col) (C : ℕ → RRow → ℚ) (T' : ℕ → ℕ → St), (∀ j w r c, r < 128 → c < 128 → Finite32 (T' j w r c)) ∧ ∀ c, Recent old C c → LibAtt L hs o x y c T T' := by
  obtain ⟨nx, no, hn⟩ := libNorm_stream_exists L o x
  choose C T' f hb hf using fun j => libHead_exists L nx (hs.getD j []) (fun k => old k j) (T j) (hT j)
  choose d hd using fun s => libRow_some (outTerms f s hs)
  choose y hy using fun s => libRow_some [x s, d s]
  refine ⟨y, C, T', hb, fun c ⟨c0, ck⟩ => ⟨nx, no, f, d, ⟨hn, fun j h hj => ?_, fun s _ => hd s, fun s _ => hy s⟩⟩⟩
  have := hf j (fun k => c k j) ⟨congrFun c0 j, fun k k1 k2 => congrFun (ck k k1 k2) j⟩
  rwa [List.getD_eq_getElem?_getD, hj] at this

theorem libUnits_exist (nx : Col) (units : List Raw) : ∃ ps, LibUnits L nx units ps := by
  induction units with
  | nil => exact ⟨[], trivial⟩
  | cons r rs ih =>
    obtain ⟨ps, h⟩ := ih
    obtain ⟨g, hg⟩ := libRow_some (termsOf nx r.gate)
    obtain ⟨u, hu⟩ := libRow_some (termsOf nx r.up)
    obtain ⟨p, hp⟩ := libRow_some [L.silu16 g * u]
    exact ⟨p :: ps, ⟨g, u, ⟨hg, hu, hp⟩⟩, h⟩

theorem libFF_exists (units : List Raw) (o : ℕ → ℚ) (x : Col) : ∃ y, LibFF L units o x y := by
  obtain ⟨nx, no, hn⟩ := libNorm_stream_exists L o x
  obtain ⟨ps, hp⟩ := libUnits_exist L nx units
  choose d hd using fun s => libRow_some (downTerms s units ps)
  choose y hy using fun s => libRow_some [x s, d s]
  exact ⟨y, nx, no, ps, d, ⟨hn, hp, fun s _ => hd s, fun s _ => hy s⟩⟩

/-! ### one position -/

/-- all states are finite 32-bit numbers -/
def StateBits (T : ℕ → ℕ → ℕ → St) : Prop := ∀ l j w r c, r < 128 → c < 128 → Finite32 (T l j w r c)

/-- One position of the eleven layers: `o` the numbers in the original columns, `X` the streams, `old` the remembered numbers of the three positions before (by position, part, key head and row), `C` those of this position, `T`, `T'` the
states before and behind. -/
structure LibHere (row : Col) (o : ℕ → ℕ → ℚ) (X : ℕ → Col) (old : ℕ → ℕ → ℕ → RRow → ℚ) (C : ℕ → ℕ → RRow → ℚ) (T T' : ℕ → ℕ → ℕ → St) : Prop where
  emb : ∀ s, s < 1408 → X 1 s = row s
  ff : ∀ l, 1 ≤ l → l % 2 = 0 → LibFF L (ff l) (o l) (X l) (X (l + 1))
  att : ∀ l, l % 2 = 1 → ∀ c, Recent (fun k => old k l) (C l) c → LibAtt L (hd l) (o l) (X l) (X (l + 1)) c (T l) (T' l)

theorem libHere_exists (row : Col) (o : ℕ → ℕ → ℚ) (old : ℕ → ℕ → ℕ → RRow → ℚ) (T : ℕ → ℕ → ℕ → St) (hT : StateBits T) : ∃ X C T', StateBits T' ∧ LibHere L row o X old C T T' := by
  choose yf hf using fun l => libFF_exists L (Chip.ff l) (o l)
  choose ya C T' hb ha using fun l x => libAtt_exists L (hd l) (o l) x (fun k => old k l) (T l) (hT l)
  let X : ℕ → Col := fun l => Nat.rec row (fun l x => if l = 0 then row else if l % 2 = 0 then yf l x else ya l x) l
  have step : ∀ l, X (l + 1) = if l = 0 then row else if l % 2 = 0 then yf l (X l) else ya l (X l) := fun _ => rfl
  refine ⟨X, fun l => C l (X l), fun l => T' l (X l), fun l => hb l (X l), fun s _ => rfl, fun l h1 h2 => ?_, fun l h2 c hc => ?_⟩
  · rw [step, ite_eq_right (by omega), ite_eq_left h2]; exact hf l (X l)
  · rw [step, ite_eq_right (by omega), ite_eq_right (by omega)]; exact ha l (X l) c hc

/-! ### the output side -/

/-- whatever an original layer reads from its state, its operations have results -/
theorem libGoes_exists (Q : LayerQ) (act : ℚ → ℚ) (x m : ℕ → ℚ) (hm : ∀ i, i < 4096 → |m i| < 2 ^ 128) : ∃ W y, W.m = m ∧ LibGoes L Q act x W y := by
  obtain ⟨n₁, h1⟩ := libNormG_exists L 3968 Q.gain1 x
  choose z hz using fun i => libRow_some (prods (Q.gate i) n₁)
  choose p hp using fun i => libRow_some [m i * act (z i)]
  choose d hd using fun k => libRow_some ((List.range 4096).map fun i => Q.out k i * p i)
  choose h hh using fun k => libRow_some [x k, d k]
  obtain ⟨n₂, h2⟩ := libNormG_exists L 3968 Q.gain2 h
  choose g hg using fun i => libRow_some (prods (Q.ffGate i) n₂)
  choose u hu using fun i => libRow_some (prods (Q.ffUp i) n₂)
  choose e he using fun i => libRow_some [L.silu16 (g i) * u i]
  choose c hc using fun k => libRow_some ((List.range 9216).map fun i => Q.down k i * e i)
  choose y hy using fun k => libRow_some [h k, c k]
  exact ⟨⟨n₁, z, m, p, d, h, n₂, g, u, e, c⟩, y, rfl, ⟨h1, fun i _ => hz i, hm, fun i _ => hp i, fun k _ => hd k, fun k _ => hh k, h2, fun i _ => hg i, fun i _ => hu i, fun i _ => he i, fun k _ => hc k, fun k _ => hy k⟩⟩

theorem libAllGo_exists (Ls : List (LayerQ × Bool)) (x : ℕ → ℚ) : ∃ y, LibAllGo L Ls x y := by
  induction Ls generalizing x with
  | nil => exact ⟨x, fun _ _ => rfl⟩
  | cons l Ls ih =>
    obtain ⟨Q, r⟩ := l
    obtain ⟨W, z, _, hz⟩ := libGoes_exists L Q (if r = true then L.silu else L.sigm) x (fun _ => 0) fun _ _ => by rw [abs_zero]; positivity
    obtain ⟨y, hy⟩ := ih z
    exact ⟨y, W, z, hz, hy⟩

/-- for every stream behind the machine there are scores -/
theorem libScores_exist {txt : ℕ → ℕ} (W : TailQ txt) (y : Col) : ∃ sc, LibScores L W y sc := by
  obtain ⟨x, hx⟩ := libAllGo_exists L W.layers (behindQ y)
  obtain ⟨n, hn⟩ := libNormG_exists L 3968 W.out.gain x
  choose sc hs using fun r => libRow_some (prods (W.out.row r) n)
  exact ⟨sc, x, n, hx, hn, fun r _ => hs r⟩

end

/-! ### all positions -/

/-- **Runs of a library exist.**  Whatever stands before the start token (tokens `ids0`, streams `x0`, remembered numbers `c0`), from states `T0` of finite 32-bit numbers, for every library, all original layers and every sampler there
is an endless run that begins with the token `go`. -/
theorem libSeq_exists (L : Lib) {txt : ℕ → ℕ} (W : TailQ txt) (Sm : Sampler) (go : ℕ) (ids0 : ℕ → ℕ) (x0 : ℕ → ℕ → Col) (c0 : Cache) (T0 : States)
    (hT : ∀ n, n < 3 → ∀ l j w r c, r < 128 → c < 128 → Finite32 (T0 l j w n r c)) :
    ∃ (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (T : States), (∀ N, LibRuns L W Sm N ids x c T) ∧ ids 3 = go ∧
      ∀ n, n < 3 → ids n = ids0 n ∧ x n = x0 n ∧ c n = c0 n ∧ ∀ l j w, T l j w n = T0 l j w n := by
  -- the relation between a position and the three before it
  let R : ℕ → Place → Place → Place → Place → Prop := fun n p q r t => StateBits r.T →
    (StateBits t.T ∧ LibHere L (rowCol txt t.id) (fun _ _ => 0) t.X (fun k => if k = 1 then r.C else if k = 2 then q.C else p.C) t.C r.T t.T) ∧
      if n = 3 then t.id = go else ∃ sc, LibScores L W (withText (r.X 23)) sc ∧ CanTake Sm 478656 60 sc t.id
  have hR : ∀ n p q r, ∃ t, R n p q r t := by
    intro n p q r
    by_cases hb : StateBits r.T
    · obtain ⟨i, hi⟩ : ∃ i, if n = 3 then i = go else ∃ sc, LibScores L W (withText (r.X 23)) sc ∧ CanTake Sm 478656 60 sc i := by
        by_cases h : n = 3
        · exact ⟨go, by rw [ite_eq_left h]⟩
        · obtain ⟨sc, h1⟩ := libScores_exist L W (withText (r.X 23))
          obtain ⟨t, h2⟩ := can_take_exists Sm (V := 478656) (by norm_num) 60 sc
          exact ⟨t, by rw [ite_eq_right h]; exact ⟨sc, h1, h2⟩⟩
      obtain ⟨X, C, T', h⟩ := libHere_exists L (rowCol txt i) (fun _ _ => 0) (fun k => if k = 1 then r.C else if k = 2 then q.C else p.C) r.T hb
      exact ⟨⟨i, X, C, T'⟩, fun _ => ⟨h, hi⟩⟩
    · exact ⟨p, fun h => absurd h hb⟩
  let P0 : ℕ → Place := fun n => ⟨ids0 n, x0 n, c0 n, fun l j w => T0 l j w n⟩
  obtain ⟨f, f0, f1, f2, hf⟩ := exists_seq R hR (P0 0) (P0 1) (P0 2)
  have bits : ∀ n, StateBits (f (n + 2)).T := by
    intro n
    induction n with
    | zero => rw [f2]; exact fun l j w r c => hT 2 (by norm_num) l j w r c
    | succ n ih => exact (hf n ih).1.1
  refine ⟨fun n => (f n).id, fun n => (f n).X, fun n => (f n).C, fun l j w n => (f n).T l j w, fun N => ⟨fun n hn _ => ?_, fun n hn _ => ?_⟩, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    obtain ⟨⟨_, h⟩, _⟩ := hf m (bits m)
    refine ⟨h.emb, fun l h1 _ h2 => h.ff l h1 h2, fun l _ h2 => ?_⟩
    refine h.att l h2 (fun k => (f (m + 3 - k)).C l) ⟨rfl, fun k k1 k2 => ?_⟩
    interval_cases k <;> simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have h := (hf (m + 1) (bits (m + 1))).2
    rw [ite_eq_right (by omega)] at h
    exact h
  · have h := (hf 0 (bits 0)).2
    rwa [ite_eq_left (by omega)] at h
  · have e : f n = P0 n := by interval_cases n <;> assumption
    show (f n).id = ids0 n ∧ (f n).X = x0 n ∧ (f n).C = c0 n ∧ ∀ l j w, (f n).T l j w = T0 l j w n
    rw [e]; exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

/-! ### the states that a loader writes -/

theorem finite32_of {x : ℚ} (h : Bits24 x) (h1 : |x| ≤ 2 ^ 24) : Finite32 x := ⟨h, h1.trans_lt (by norm_num)⟩
theorem finite32_zero : Finite32 0 := finite32_of bits24_zero (by norm_num)
theorem finite32_int {z : ℤ} (h : |z| ≤ 2 ^ 24) : Finite32 z := finite32_of (bits24_int h) (by exact_mod_cast h)

theorem finite32_B (n : ℤ) (hn : |n| ≤ 2 ^ 24) (p : Prop) [Decidable p] : Finite32 (n * B p) := by
  by_cases h : p
  · rw [B_true h, mul_one]; exact finite32_int hn
  · rw [B_false h, mul_zero]; exact finite32_zero

theorem finite32_rowOf {f : ℕ → ℚ} (h : ∀ i, Finite32 (f i)) (c : ℕ) : Finite32 (rowOf f c) := by
  unfold rowOf
  split_ifs
  · exact_mod_cast finite32_int (z := 16777216) (by norm_num)
  · exact h _

theorem finite32_bitRow (n a c : ℕ) : Finite32 (bitRow n a c) := finite32_rowOf (fun i => by
  split_ifs
  · exact_mod_cast finite32_B 128 (by norm_num) (a.testBit i = true)
  · exact finite32_zero) c

theorem finite32_regRow (w : Word) (c : ℕ) : Finite32 (regRow w c) := finite32_rowOf (fun j => by
  cases regCols[j]? with
  | none => exact finite32_zero
  | some p =>
    show Finite32 (if j + 2 = bitCol p.1 then 128 * B (w.toNat.testBit p.1 = true) else 0)
    split_ifs
    · exact_mod_cast finite32_B 128 (by norm_num) (w.toNat.testBit p.1 = true)
    · exact finite32_zero) c

theorem finite32_tableRow (words : ℕ → Word) (base r c : ℕ) : Finite32 (tableRow words base r c) := finite32_rowOf (fun j => by
  split_ifs
  · have h : M.byte (words (base + 16 * (r % 64) + 8 * (j / 32) + j % 32 / 4)) (j % 4) < 256 := Nat.mod_lt _ (by norm_num)
    have := finite32_int (z := (M.byte (words (base + 16 * (r % 64) + 8 * (j / 32) + j % 32 / 4)) (j % 4) : ℤ)) (by rw [abs_of_nonneg (by positivity)]; omega)
    exact_mod_cast this
  · exact finite32_zero) c

theorem finite32_half (n : ℕ) : Finite32 (128 * (1 / 2) ^ n) := by
  refine finite32_of ⟨1, 7 - n, by norm_num, ?_⟩ ?_
  · rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, one_div, inv_pow, div_eq_mul_inv]; norm_num
  · have h : (1 / 2 : ℚ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [abs_of_pos (by positivity)]; norm_num at h ⊢; linarith

/-- **What a loader writes are finite 32-bit numbers.** -/
theorem loadS_finite (E : M.Env) (s : M.State) (l j x n r c : ℕ) : Finite32 (loadS E s l j x n r c) := by
  have big : Finite32 (16777216 : ℚ) := by exact_mod_cast finite32_int (z := 16777216) (by norm_num)
  have full : Finite32 (128 : ℚ) := by exact_mod_cast finite32_int (z := 128) (by norm_num)
  unfold loadS
  repeat' first
    | exact finite32_zero
    | exact big
    | exact full
    | exact finite32_bitRow _ _ _
    | exact finite32_tableRow _ _ _ _
    | exact finite32_regRow _ _
    | exact finite32_half _
    | split

end Chip
