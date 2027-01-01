/-
Chip.FloatAtt: an attention part in the machine's arithmetic gives the exact stream.  The relation `Kept` between the exact states and the machine's is the invariant over the positions: tables of bits
and read-only tables are equal; the four halving counters agree up to a small relative error.
-/
import Chip.FloatNamed
import Chip.Corr
import Chip.Check.A1
import Chip.Check.A3
import Chip.Check.A5
import Chip.Check.A7
import Chip.Check.A9
import Chip.Check.A11
import Chip.Check.A13
import Chip.Check.A15
import Chip.Check.A17
import Chip.Check.A19
import Chip.Check.A21

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the finite checks -/

/-- every stored row of every attention part passes the check -/
theorem parts_checked {l : ℕ} (h2 : l < 22) (e : l % 2 = 1) : partA l = true ∧ outsB l = true := by
  interval_cases l <;> first | omega | skip
  exacts [⟨Check.rowsA1, Check.outsA1⟩, ⟨Check.rowsA3, Check.outsA3⟩, ⟨Check.rowsA5, Check.outsA5⟩, ⟨Check.rowsA7, Check.outsA7⟩, ⟨Check.rowsA9, Check.outsA9⟩,
    ⟨Check.rowsA11, Check.outsA11⟩, ⟨Check.rowsA13, Check.outsA13⟩, ⟨Check.rowsA15, Check.outsA15⟩, ⟨Check.rowsA17, Check.outsA17⟩, ⟨Check.rowsA19, Check.outsA19⟩,
    ⟨Check.rowsA21, Check.outsA21⟩]

/-! ### the relation between the states -/

/-- value head `w` of key head `j` of part `l` is there: it has output rows -/
def Live (l j w : ℕ) : Prop := w < 2 ∧ ∃ h, (hd l)[j]? = some h ∧ kind (10 + w) h ≠ []

/-- The exact state `S` and the machine's state `T` of value head `w` of key head `j` of part `l`.  Counters: `KeptC`.  Read-only tables (parts 5, 7 and 17) and tables of bits: the machine's state is
the exact one, and its entries are what such a table holds. -/
def Kept (l j w : ℕ) (S T : St) : Prop :=
  Live l j w → if cntHead l j = true then KeptC S T else if l = 5 ∨ l = 7 ∨ l = 17 then TabRows S ∧ SameSt T S else Clean S ∧ SameSt T S

/-! ### the three families on named heads -/

theorem get_mem {α : Type} {l : List α} {j : ℕ} {a : α} (h : l[j]? = some a) : a ∈ l := List.mem_of_getElem? h

theorem newRow_refs {σ : Vals} {n : ℕ} (h0 : σ n 0 = 1) (cs : List Ch) :
    newRow σ n (refCh (cst 1) ++ cs) 0 = 16777216 ∧ newRow σ n (refCh (cst 1) ++ cs) 1 = 16777216 := by
  unfold newRow refCh
  constructor <;> simp only [List.cons_append, List.find?_cons] <;> rw [chv_now, ev_smul, ev_cst _ h0] <;> norm_num

/-- the value heads of a table of bits -/
def BitsN (g : HD) : Prop := ∀ v ∈ g.vh, (v.a = [] ∨ v.a = smul 238 isTCO) ∧ ∃ cs, v.v = refCh (cst 1) ++ cs

theorem bitsN_all {l j : ℕ} {g : HD} (hg : (headsOf l)[j]? = some g) (hc : cntHead l j = false) (ht : ¬(l = 5 ∨ l = 7 ∨ l = 17)) : BitsN g := by
  have reg : ∀ n f g' dest, BitsN (regHead n f g' dest) := fun n f g' dest v hv => by rw [List.mem_singleton.mp hv]; exact ⟨Or.inl rfl, _, rfl⟩
  have hm := get_mem hg
  unfold headsOf at hg hm
  split at hg
  · -- the first part: key heads 0, 4 and 5
    have hj : j < 6 := (List.getElem?_eq_some_iff.mp hg).1
    interval_cases j
    · cases hg; exact reg _ _ _ _
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · cases hg; exact reg _ _ _ _
    · cases hg; exact reg _ _ _ _
  · exact absurd hc (by simp [cntHead])
  · exact absurd (Or.inl rfl) ht
  · exact absurd (Or.inr (Or.inl rfl)) ht
  · simp only at hm
    rcases List.mem_append.mp (show g ∈ [fileHead rs1Id (fun i => 761 + i), fileHead rs2Id (fun i => 793 + i), fileHead rdId (fun i => 825 + i)] ++ tab 4 quoHead from hm) with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> intro v hv <;> rw [List.mem_singleton.mp hv] <;> exact ⟨Or.inl rfl, _, rfl⟩
    · obtain ⟨i, _, rfl⟩ := mem_tab hm
      intro v hv; obtain ⟨x, _, rfl⟩ := mem_tab hv; exact ⟨Or.inl rfl, _, rfl⟩
  · simp only at hm
    rcases List.mem_append.mp (show g ∈ tab 4 (digHead 1) ++ tab 4 (digHead 2) from hm) with hm | hm <;> obtain ⟨i, _, rfl⟩ := mem_tab hm <;> intro v hv <;>
      obtain ⟨x, _, rfl⟩ := mem_tab hv <;> exact ⟨Or.inl rfl, _, rfl⟩
  · simp only at hm
    obtain ⟨i, _, rfl⟩ := mem_tab hm; intro v hv; obtain ⟨x, _, rfl⟩ := mem_tab hv; exact ⟨Or.inl rfl, _, List.append_assoc _ _ _⟩
  · simp only at hm
    obtain ⟨i, _, rfl⟩ := mem_tab hm; intro v hv; obtain ⟨x, _, rfl⟩ := mem_tab hv; exact ⟨Or.inl rfl, _, List.append_assoc _ _ _⟩
  · exact absurd (Or.inr (Or.inr rfl)) ht
  · simp only at hm
    rw [List.mem_singleton.mp (show g ∈ [textHead] from hm)]
    intro v hv; obtain ⟨x, _, rfl⟩ := mem_tab hv; exact ⟨Or.inr rfl, _, rfl⟩
  · simp at hg

/-- a read-only table: no keys and no decay -/
theorem tables_all {l : ℕ} {g : HD} (hm : g ∈ headsOf l) (ht : l = 5 ∨ l = 7 ∨ l = 17) : g.k = [] ∧ ∀ v ∈ g.vh, v.a = [] := by
  rcases ht with rfl | rfl | rfl
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => romHead h fun b => 2918 + b) from hm)
    exact ⟨rfl, fun v hv => by obtain ⟨x, _, rfl⟩ := mem_tab hv; rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => romHead (16 + h) fun b => 562 + b) from hm)
    exact ⟨rfl, fun v hv => by obtain ⟨x, _, rfl⟩ := mem_tab hv; rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 dromHead from hm)
    exact ⟨rfl, fun v hv => by obtain ⟨x, _, rfl⟩ := mem_tab hv; rfl⟩

/-- at a position of a run one pair of rows is read, or none -/
theorem tables_rows {σ : Vals} {n : ℕ} (hS : Site (σ n)) {l : ℕ} {g : HD} (hm : g ∈ headsOf l) (ht : l = 5 ∨ l = 7 ∨ l = 17) : ∃ p, p < 64 ∧ (rowsOn σ n g.q = [] ∨ rowsOn σ n g.q = [p, p + 64]) := by
  rcases ht with rfl | rfl | rfl
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => romHead h fun b => 2918 + b) from hm)
    exact rom_rows hS i (by omega) _
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => romHead (16 + h) fun b => 562 + b) from hm)
    exact rom_rows hS (16 + i) (by omega) _
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 dromHead from hm)
    exact drom_rows hS i hi

/-! ### halving counters -/

/-- behind a token that is no reset the second row holds the constants -/
theorem cnt_row1 {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (h0 : σ n 0 = 1) (hr : ev (σ n) reset = 0) (S : St) (c : ℕ) :
    stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S 1 c = if c < 2 then 16777216 else 0 := by
  have ha : (0 : ℚ) < ev (σ n) (cntVH reset stp dest).b := by show 0 < ev (σ n) always; unfold always; rw [ev_cst _ h0]; norm_num
  unfold stepSt
  rw [cnt_keys h0 (Or.inl hr), ite_eq_right (c := ev (σ n) reset = 1) (by rw [hr]; norm_num), ite_eq_left ⟨by simp, ha⟩]
  show newRow σ n (refCh (neg reset) ++ [bitCh 2 reset]) c = _
  rw [cnt_new h0 (Or.inl hr), hr]
  by_cases h2 : c < 2
  · rw [ite_eq_left h2, ite_eq_left h2]; norm_num
  · rw [ite_eq_right h2, ite_eq_right h2, mul_zero, ite_self]

/-- a counter never goes beyond 80 halvings at a position of a run, because what it reads is a power of one half with at most 80 halvings -/
theorem cnt_limit {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (h0 : σ n 0 = 1) (hr : ev (σ n) reset = 0) {S : St}
    (hv : σ n dest = vhOut σ n [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) (stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S) dest)
    (hc : σ n dest = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n dest = 1 / 2 ^ k) {m : ℕ} (hm : CntRow (stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S) m) : m ≤ 80 := by
  rw [cnt_read h0 hm (fun _ => cnt_row1 h0 hr S) (Or.inl hr), ite_eq_right (by rw [hr]; norm_num)] at hv
  rcases hc with h | ⟨k, hk, h⟩
  · rw [h] at hv; exact absurd hv.symm (by positivity)
  · by_contra hcon
    have : ((1 : ℚ) / 2) ^ m < (1 / 2) ^ k := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    rw [← hv, h, one_div_pow] at this
    exact lt_irrefl _ this

section
variable {own slot : ℕ → ℕ} {y : ℕ → Col} {σ : Vals} {n : ℕ} (H : ∀ k, k < 4 → Agree own (y (n - k)) (σ (n - k))) (h0 : σ n 0 = 1) {g : HD} (hs : small g = true) {rs : List RRow}
  (hr : chkRows own slot (hdRows g) rs = true) {A : Arith} {nx : Col} {c : ℕ → RRow → ℚ} (K : HeadOk A y n nx c rs) {T T' : ℕ → St} {f : ℕ → ℕ → ℚ} (R : HeadRun A nx c rs T T' f)
include H h0 hs hr K R

/-- a table of bits -/
theorem bits_exact {w : ℕ} {v : VH} (hv : g.vh[w]? = some v) (hw : w < 2) (hne : kind (10 + w) rs ≠ []) (C : CrispR y n rs w) (hB : BitsN g)
    (hT : ev (σ n) isTCO = 0 ∨ (v.a = smul 238 isTCO → ev (σ n) isTCO = 1 ∧ ev (σ n) v.b ≤ 0)) {S : St}
    (hS : Clean S) (hT' : SameSt (T w) S) :
    SameSt (T' w) (stepR y n rs w S) ∧ Clean (stepR y n rs w S) ∧ ∀ r ∈ kind (10 + w) rs,
      f w r.i = max (formR (y n) (kind (4 + w) rs) r.i) 0 * readCol (stepR y n rs w S) (onR y n (kind 0 rs)) r.i ∧ ∃ z : ℕ, z ≤ 256 ∧ f w r.i = (z : ℚ) / 2 ^ 15 := by
  obtain ⟨e2, e6, e8⟩ := named_vh H hs hr hv hw
  obtain ⟨ha, cs, hcs⟩ := hB v (get_mem hv)
  refine head_bits K R hw hne C ?_ (fun _ => ?_) hS hT'
  · rw [e6, e8]
    rcases ha with ha | ha
    · left; rw [ha]; exact ev_nil _
    · rcases hT with hT | hT
      · left; rw [ha, ev_smul, hT, mul_zero]
      · obtain ⟨t1, t2⟩ := hT ha
        right; rw [ha, ev_smul, t1]; exact ⟨by norm_num, not_lt.mpr t2⟩
  · rw [e2, e2, hcs]; exact newRow_refs h0 cs

omit h0 in
/-- a read-only table -/
theorem table_exact {w : ℕ} {v : VH} (hv : g.vh[w]? = some v) (hw : w < 2) (hne : kind (10 + w) rs ≠ []) (C : CrispR y n rs w) (hk : g.k = []) (ha : v.a = []) {p : ℕ} (hp : p < 64)
    (hq : rowsOn σ n g.q = [] ∨ rowsOn σ n g.q = [p, p + 64]) {S : St} (hS : TabRows S) (hT' : SameSt (T w) S) :
    SameSt (T' w) (stepR y n rs w S) ∧ TabRows (stepR y n rs w S) ∧ ∀ r ∈ kind (10 + w) rs,
      f w r.i = max (formR (y n) (kind (4 + w) rs) r.i) 0 * readCol (stepR y n rs w S) (onR y n (kind 0 rs)) r.i ∧ ∃ z : ℕ, z ≤ 256 ∧ f w r.i = (z : ℚ) / 2 ^ 15 := by
  obtain ⟨_, e6, _⟩ := named_vh H hs hr hv hw
  refine head_table K R hw hne C (by rw [e6, ha]; exact ev_nil _) (named_nokey hs hr hk) ?_ hS hT'
  rw [(named_rows H hs hr).1]
  rcases hq with hq | hq
  · exact Or.inl hq
  · exact Or.inr ⟨p, hp, hq⟩

/-- a halving counter -/
theorem counter_exact {reset stp : Form} {dest : ℕ} (hg : g = counterHead reset stp dest) (hne : kind 10 rs ≠ []) (C : CrispR y n rs 0) (hρ : Bool01 (σ n) reset)
    (hs0 : ev (σ n) reset = 0 → Bool01 (σ n) stp) (hs1 : ev (σ n) reset = 1 → ev (σ n) stp = 0) {S : St} (hS : KeptC S (T 0))
    (hv : σ n dest = vhOut σ n [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) (stepR y n rs 0 S) dest) (hc : σ n dest = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n dest = 1 / 2 ^ k) :
    KeptC (stepR y n rs 0 S) (T' 0) ∧ ∀ r ∈ kind 10 rs,
      f 0 r.i = max (formR (y n) (kind 4 rs) r.i) 0 * readCol (stepR y n rs 0 S) (onR y n (kind 0 rs)) r.i ∧ Short (128 * f 0 r.i) := by
  subst hg
  have gv : (counterHead reset stp dest).vh[0]? = some (cntVH reset stp dest) := rfl
  obtain ⟨e2, e6, e8⟩ := named_vh H hs hr gv (by norm_num)
  obtain ⟨o0, o1⟩ := named_rows H hs hr
  have st := stepR_eq H hs hr gv (by norm_num) S
  have ea : ev (σ n) (cntVH reset stp dest).a = 110 * ev (σ n) stp + 238 * ev (σ n) reset := by
    show ev (σ n) (smul 110 stp ++ smul 238 reset) = _; rw [ev_append, ev_smul, ev_smul]; push_cast; ring
  refine head_counter K R hne C hρ (by rw [o0]; exact cnt_query h0 hρ) (by rw [o1]; exact cnt_keys h0 hρ) (fun c => by rw [e2 c]; exact cnt_new h0 hρ c) (fun h => ?_) (fun h => ?_) ?_ hS
    (fun h m hm => ?_) fun r hr' => ?_
  · rw [e6, ea, h, hs1 h]; norm_num
  · rw [e6, ea, h]; rcases hs0 h with h' | h' <;> rw [h'] <;> norm_num
  · rw [e8]; show ev (σ n) always = 128; unfold always; rw [ev_cst _ h0]; norm_num
  · rw [st] at hv hm; exact cnt_limit h0 h hv hc hm
  · obtain ⟨o, ho, e⟩ := named_out hs hr gv (by norm_num) r hr'
    rw [e, List.mem_singleton.mp (show o ∈ [((2 : ℕ), dest, (128 : ℤ))] from ho)]

end

/-! ### one head of a run -/

theorem forall₂_at {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : List.Forall₂ R as bs) {j : ℕ} {b : β} (hj : bs[j]? = some b) : ∃ a, as[j]? = some a ∧ R a b := by
  induction h generalizing j with
  | nil => simp at hj
  | cons h1 _ ih =>
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; exact ⟨_, rfl, h1⟩
    | succ j => simpa using ih (by simpa using hj)

/-- **What the rounding proof asks of the heads of part `l` at position `n`**, whatever the token there is. -/
structure HeadsAt (σ : Vals) (S : States) (n l : ℕ) : Prop where
  /-- queries, keys, gates and written numbers are sharp -/
  crisp : ∀ g ∈ headsOf l, ReadCrisp σ n g ∧ WriteCrisp σ n g
  /-- the pieces of a payload, over which some channels take a difference, are 0 or 1 at this position and at the three before it -/
  pieces : ∀ last, (last = isF1 ∨ last = isF2 ∨ last = isSS0 ++ isSS1) → ∀ k, k < 4 → ∀ i, i < 15 → ∃ z : ℤ, ev (σ (n - k)) (pieceF last i) = z ∧ 0 ≤ z ∧ z ≤ 1
  /-- each of the four counters is reset, or goes on by one step, or waits; and its value is what the head reads -/
  counter : ∀ j g, cntHead l j = true → (headsOf l)[j]? = some g → ∃ reset stp dest, g = counterHead reset stp dest ∧
    Bool01 (σ n) reset ∧ (ev (σ n) reset = 0 → Bool01 (σ n) stp) ∧ (ev (σ n) reset = 1 → ev (σ n) stp = 0) ∧
    σ n dest = vhOut σ n [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) (S l j 0 n) dest ∧ (σ n dest = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n dest = 1 / 2 ^ k)
  /-- a read-only table shows one pair of rows, or none -/
  pairs : l = 5 ∨ l = 7 ∨ l = 17 → ∀ g ∈ headsOf l, ∃ p, p < 64 ∧ (rowsOn σ n g.q = [] ∨ rowsOn σ n g.q = [p, p + 64])
  /-- the buffer for the text of a call is cleared only at the tag that opens the call, and nothing is written into it there -/
  clear : ev (σ n) isTCO = 0 ∨ ∀ g ∈ headsOf l, ∀ v ∈ g.vh, v.a = smul 238 isTCO → ev (σ n) isTCO = 1 ∧ ev (σ n) v.b ≤ 0

section
variable (D : DataOk) {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N : Net row x S) (hrow : ∀ n, 3 ≤ n → RowBase (row n))
  (hbef : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v)) {n : ℕ} (hn : 3 ≤ n) {l : ℕ} (h2 : l < 22) (e : l % 2 = 1) (G : HeadsAt (sigN x) S n l)
include D N hrow hbef hn h2 e G

/-- **One value head at one position.**  The state stays in the relation `Kept`, and what the head hands to its output rows is exact. -/
theorem live_at {A : Arith} {nx : Col} {c : ℕ → RRow → ℚ} {F F' : ℕ → St} {f : ℕ → ℕ → ℚ} {j : ℕ} {rs : List RRow} (hj : (hd l)[j]? = some rs)
    (K : HeadOk A (fun m => x m l) n nx c rs) (R : HeadRun A nx c rs F F' f) {w : ℕ} (hw : w < 2) (hne : kind (10 + w) rs ≠ []) (hK : Kept l j w (S l j w (n - 1)) (F w)) :
    Kept l j w (S l j w n) (F' w) ∧ ∀ r ∈ kind (10 + w) rs,
      f w r.i = max (formR (x n l) (kind (4 + w) rs) r.i) 0 * readCol (S l j w n) (onR (fun m => x m l) n (kind 0 rs)) r.i ∧
        (bif cntHead l j then Short (128 * f w r.i) else ∃ z : ℕ, z ≤ 256 ∧ f w r.i = (z : ℚ) / 2 ^ 15 : Prop) := by
  have h0 : sigN x n 0 = 1 := by rw [sigN_at N hrow hn]; simp [sig]
  obtain ⟨g, hg, hr⟩ := forall₂_at (D.heads l h2 e) hj
  have hs := heads_small D h2 e g (get_mem hg)
  obtain ⟨v, hv⟩ := named_live hs hr hw hne
  have H : ∀ k, k < 4 → Agree (T0.own l) ((fun m => x m l) (n - k)) (sigN x (n - k)) := fun k _ => net_agree D N hrow hbef (n - k) l (by omega) (by omega)
  obtain ⟨cR, cW⟩ := G.crisp g (get_mem hg)
  have C := named_crisp (y := fun m => x m l) H hs hr cR cW hv hw
  have st : S l j w n = stepR (fun m => x m l) n rs w (S l j w (n - 1)) := (N.at' n hn).state l j rs hj w hw hne
  have hlive : Live l j w := ⟨hw, rs, hj, hne⟩
  have hK := hK hlive
  rw [st]
  by_cases hc : cntHead l j = true
  · -- one of the four counters
    rw [ite_eq_left hc] at hK
    obtain ⟨reset, stp, dest, rfl, r1, r2, r3, r4, r5⟩ := G.counter j g hc hg
    have w0 : w = 0 := by have := (List.getElem?_eq_some_iff.mp hv).1; have : w < 1 := this; omega
    subst w0
    obtain ⟨a, b⟩ := counter_exact H h0 hs hr K R rfl hne C r1 r2 r3 hK (by rw [← st]; exact r4) r5
    refine ⟨fun _ => by rw [ite_eq_left hc]; exact a, fun r hr' => ?_⟩
    rw [hc, Bool.cond_true]; exact b r hr'
  · have hc' : cntHead l j = false := by simpa using hc
    rw [ite_eq_right hc] at hK
    by_cases ht : l = 5 ∨ l = 7 ∨ l = 17
    · -- a read-only table
      rw [ite_eq_left ht] at hK
      obtain ⟨hk, ha⟩ := tables_all (get_mem hg) ht
      obtain ⟨p, hp, hq⟩ := G.pairs ht g (get_mem hg)
      obtain ⟨a, b, d⟩ := table_exact H hs hr K R hv hw hne C hk (ha v (get_mem hv)) hp hq hK.1 hK.2
      refine ⟨fun _ => by rw [ite_eq_right hc, ite_eq_left ht]; exact ⟨b, a⟩, fun r hr' => ?_⟩
      rw [hc', Bool.cond_false]; exact d r hr'
    · rw [ite_eq_right ht] at hK
      obtain ⟨a, b, d⟩ := bits_exact H h0 hs hr K R hv hw hne C (bitsN_all hg hc' ht) (G.clear.imp id fun h => h g (get_mem hg) v (get_mem hv)) hK.1 hK.2
      refine ⟨fun _ => by rw [ite_eq_right hc, ite_eq_right ht]; exact ⟨b, a⟩, fun r hr' => ?_⟩
      rw [hc', Bool.cond_false]; exact d r hr'

end

/-! ### the marker column -/

/-- Column 217 holds the marker for the last norm, value 155, before every part, and no other column does.  It is no value that the circuit computes with: no stored row reads it (`readsE`). -/
theorem tau_column : ((List.range 22).all fun i => (List.range 1408).all fun s => Nat.beq (T0.own (i + 1) s) 155 == Nat.beq s 217) = true := by decide +kernel
theorem own_tau {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 22) {s : ℕ} (hs : s < 1408) : T0.own l s = 155 ↔ s = 217 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp tau_column (l - 1) (List.mem_range.mpr (by omega))) s (List.mem_range.mpr hs)
  rw [show l - 1 + 1 = l by omega, beq_iff_eq] at this
  constructor <;> intro h
  · rw [h, show Nat.beq 155 155 = true from rfl] at this; exact Nat.eq_of_beq_eq_true this.symm
  · subst h; rw [show Nat.beq 217 217 = true from rfl] at this; exact Nat.eq_of_beq_eq_true this

/-- the stream with -1 in the marker column, as it is at every token of the machine -/
def hideCol (x : Col) : Col := fun s => if s = 217 then -1 else x s
/-- the values with -1 as the marker -/
def plainTau (σ : Val) : Val := fun v => if v = 155 then -1 else σ v

theorem Holds.hide {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 22) {x : Col} {σ : Val} (H : Holds (T0.own l) x σ) : Holds (T0.own l) (hideCol x) (plainTau σ) := by
  refine ⟨H.one, fun s hs => by unfold hideCol; rw [ite_eq_right (by omega)]; exact H.cst s hs, fun s hs => ?_⟩
  by_cases h : s = 217
  · subst h
    have := (own_tau h1 h2 (s := 217) (by norm_num)).mpr rfl
    unfold hideCol plainTau; rw [ite_eq_left rfl, ite_eq_left this]
  · by_cases hs' : s < 1408
    · have n := fun h' => h ((own_tau h1 h2 hs').mp h')
      unfold hideCol plainTau; rw [ite_eq_right h, ite_eq_right n]; exact H.col s hs
    · have n : T0.own l s ≠ 155 := by rw [T0_far _ _ (by omega)]; decide
      unfold hideCol plainTau; rw [ite_eq_right h, ite_eq_right n]; exact H.col s hs

/-- the marker: -1 at a token of the machine, a tiny number at a token of the text -/
def TauOk (y : ℚ) : Prop := y = -1 ∨ y = 1 / 2 ^ 40
theorem TauOk.short {y : ℚ} (h : TauOk y) : Short y ∧ Short (y / 2 ^ 37) ∧ |y| ≤ 256 := by
  rcases h with rfl | rfl
  · exact ⟨⟨-1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨-1, -37, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨⟨1, -40, by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨1, -77, by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num [abs_of_pos]⟩

/-- **The columns before a part**, when the values are ready: short numbers, small beside the constants, and, but for the marker, in their ranges. -/
theorem columns_at (D : DataOk) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 22) {x : Col} {σ : Val} (H : Holds (T0.own l) x σ) (z : σ 4095 = 0) (Q : Ready (plainTau σ)) (tau : TauOk (σ 155)) {s : ℕ} (hs : s < 1408) :
    Short (x s) ∧ (62 ≤ s → Short (x s / 2 ^ 37) ∧ |x s| ≤ 256) ∧ (s ≠ 217 → Ranged (x s) (rgC l s)) := by
  have z' : plainTau σ 4095 = 0 := by unfold plainTau; rw [ite_eq_right (by norm_num)]; exact z
  by_cases h : s = 217
  · subst h
    have : x 217 = σ 155 := by rw [H.col 217 (by norm_num), (own_tau h1 h2 (s := 217) (by norm_num)).mpr rfl]
    rw [this]; exact ⟨tau.short.1, fun _ => tau.short.2, fun h => absurd rfl h⟩
  · have r := column_range D h1 h2 (H.hide h1 h2) z' Q.range hs
    unfold hideCol at r
    rw [ite_eq_right h] at r
    refine ⟨ranged_short0 r, fun h62 => ?_, fun _ => r⟩
    unfold rgC at r; rw [ite_eq_right (by omega)] at r
    exact ranged_short r

theorem rgC_tau {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 22) : (rgC l 217).lo < 0 := by
  unfold rgC; rw [ite_eq_right (by norm_num), (own_tau h1 h2 (s := 217) (by norm_num)).mpr rfl]; decide +kernel

/-! ### the whole part -/

section
variable (D : DataOk) {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N : Net row x S) (hrow : ∀ n, 3 ≤ n → RowBase (row n))
  (hbef : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v)) {n : ℕ} (hn : 3 ≤ n) {l : ℕ} (h2 : l < 22) (e : l % 2 = 1) (G : HeadsAt (sigN x) S n l)
include D N hrow hbef hn h2 e G

/-- **An attention part in the machine's arithmetic gives the exact stream**, at every position where the values are ready and the heads are sharp.  `x'`, `y'`: the rounded streams before and behind the part; `c k j r`: the number
that row `r` of key head `j` gave `k` positions back; `F`, `F'`: the machine's states before and behind the position. -/
theorem att_at (Q : Ready (plainTau (sigN x n))) (tau : TauOk (sigN x n 155)) {A : Arith} {x' y' : Col} {c : ℕ → ℕ → RRow → ℚ} {F F' : ℕ → ℕ → St} (hx : ∀ s, s < 1408 → x' s = x n l s)
    (hc : ∀ k, 1 ≤ k → k < 4 → ∀ j h, (hd l)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c k j r = rdot (x (n - k) l) r.es ∧ Short (c k j r))
    (hK : ∀ j w, Kept l j w (S l j w (n - 1)) (F j w)) (R : AttRun A (hd l) x' y' c F F') :
    (∀ s, s < 1408 → y' s = x n (l + 1) s) ∧ (∀ j h, (hd l)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c 0 j r = rdot (x n l) r.es ∧ Short (c 0 j r)) ∧
      ∀ j w, Kept l j w (S l j w n) (F' j w) := by
  obtain ⟨nx, f, d, hnorm, hheads, hrows, hy⟩ := R
  obtain ⟨pA, pO⟩ := parts_checked h2 e
  have z : sigN x n 4095 = 0 := by rw [sigN_at N hrow hn]; simp [sig]
  have Hl : ∀ k, 1 ≤ k → k ≤ 22 → Holds (T0.own k) (x n k) (sigN x n) := fun k k1 k2 => by rw [sigN_at N hrow hn]; exact tok_holds D (net_early N hn) (hrow n hn) k k1 k2
  have hX := fun s (hs : s < 1408) => columns_at D (by omega) (by omega) (Hl l (by omega) (by omega)) z Q tau hs
  have hY := fun s (hs : s < 1408) => columns_at D (by omega) (by omega) (Hl (l + 1) (by omega) (by omega)) z Q tau hs
  have hnx := stream_norm_of (Hl l (by omega) (by omega)).cst (fun s hs hs' => (hX s hs').2.1 hs) hx hnorm
  have H : ∀ k, k < 4 → Agree (T0.own l) ((fun m => x m l) (n - k)) (sigN x (n - k)) := fun k _ => net_agree D N hrow hbef (n - k) l (by omega) (by omega)
  have ok : ∀ j h, (hd l)[j]? = some h → HeadOk A (fun m => x m l) n nx (fun k => c k j) h := by
    intro j h hj
    obtain ⟨g, hg, hr⟩ := forall₂_at (D.heads l h2 e) hj
    have hs := heads_small D h2 e g (get_mem hg)
    exact headOk_of pA (get_mem hj) hnx (fun s hs => (hX s hs).2.2) (hheads j h hj).now (fun k k1 k4 t ht r hr' => hc k k1 k4 j h hj t ht r hr')
      (named_decay (y := fun m => x m l) H hs hr (G.crisp g (get_mem hg)).2) (named_taps (y := fun m => x m l) H hs hr G.pieces (tapsN_all l g (get_mem hg)))
  have live := fun j h (hj : (hd l)[j]? = some h) w (hw : w < 2) hne => live_at D N hrow hbef hn h2 e G hj (ok j h hj) (hheads j h hj) hw hne (hK j w)
  refine ⟨fun s hs => ?_, fun j h hj t ht r hr => ?_, fun j w hl => ?_⟩
  · refine out_part pO (x := fun m => x m l) (n := n) (S := fun j w => S l j w n) (fun s hs => ⟨(hX s hs).1, (hX s hs).2.2⟩) (fun s hs => ⟨(hY s hs).1, (hY s hs).2.2⟩) (rgC_tau (by omega) (by omega))
      ((N.at' n hn).att l (by omega) e) (fun j h hj w hw r hr => ?_) hrows s hs _ (by rw [← hx s hs]; exact hy s hs)
    exact (live j h hj w hw (List.ne_nil_of_mem hr)).2 r hr
  · have := (ok j h hj).kept 0 (by norm_num) t ht r hr
    exact this
  · obtain ⟨hw, h, hj, hne⟩ := hl
    exact (live j h hj w hw hne).1 ⟨hw, h, hj, hne⟩

end

/-! ### at a position of a run -/

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n) (hS : ∀ m, 3 ≤ m → m ≤ n → Site (σ m))
include T hn hS

/-- at a token of the machine the marker is -1 -/
theorem tau_site : σ n 155 = -1 := (hS n hn le_rfl).1.tau
theorem plainTau_site : plainTau (σ n) = σ n := by
  funext v; unfold plainTau; split_ifs with h
  · subst h; exact (tau_site T hn hS).symm
  · rfl

/-- **At a position of a run the heads are as the rounding proof asks.** -/
theorem heads_site (h11 : (tok n).fam ≠ M.fBD) (l : ℕ) : HeadsAt σ S n l where
  crisp := crisp_all T hn hS h11 l
  pieces last hl k _ i hi := piece01 T hl (n - k) i hi
  pairs ht g hg := tables_rows (hS n hn le_rfl) hg ht
  clear := Or.inl (T.tco0 hn)
  counter j g hc hg := by
    have Sn := hS n hn le_rfl
    have h0 := T.one hn
    have cnt : ∀ {v : ℕ}, (v = 302 ∨ v = 303 ∨ v = 304 ∨ v = 440) → σ n v = 0 ∨ ∃ k : ℕ, k ≤ 80 ∧ σ n v = 1 / 2 ^ k := fun h => Sn.1.counters h
    have tx := T.text0 hn
    have place : ∀ {reset : Form} {p : Prop} [Decidable p], ev (σ n) reset = B p →
        Bool01 (σ n) reset ∧ (ev (σ n) reset = 0 → Bool01 (σ n) (neg reset ++ smul (-1) isText)) ∧ (ev (σ n) reset = 1 → ev (σ n) (neg reset ++ smul (-1) isText) = 0) := by
      intro reset p _ hp
      have e' : ev (σ n) (neg reset ++ smul (-1) isText) = 1 - ev (σ n) reset := by rw [ev_append, ev_neg _ h0, ev_smul, tx]; ring
      exact ⟨bool_of_B hp, fun h => Or.inr (by rw [e', h]; norm_num), fun h => by rw [e', h]; norm_num⟩
    unfold cntHead at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨a, b⟩, c⟩ | a
    · have a := Nat.eq_of_beq_eq_true a
      have b := Nat.le_of_ble_eq_true b
      have c := Nat.le_of_ble_eq_true c
      subst a
      obtain ⟨v1, v2, v3, _⟩ := part1_vals σ n fun j w => S 1 j w n
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
      · refine ⟨_, _, _, (Option.some.inj hg).symm, bool_of_B (T.jr hn), fun _ => bool_of_B (T.commit hn), fun h => by rw [T.commit hn]; exact B_false fun z => z.2 (B_eq_one.mp (T.jr hn ▸ h)), ?_, cnt (Or.inl rfl)⟩
        rw [T.made n hn 1 302 (Or.inl ⟨by norm_num, by norm_num⟩)]; exact v1
      · obtain ⟨p1, p2, p3⟩ := place (T.recStart hn)
        refine ⟨_, _, _, (Option.some.inj hg).symm, p1, p2, p3, ?_, cnt (Or.inr (Or.inl rfl))⟩
        rw [T.made n hn 1 303 (Or.inl ⟨by norm_num, by norm_num⟩)]; exact v2
      · obtain ⟨p1, p2, p3⟩ := place (T.vReset hn)
        refine ⟨_, _, _, (Option.some.inj hg).symm, p1, p2, p3, ?_, cnt (Or.inr (Or.inr (Or.inl rfl)))⟩
        rw [T.made n hn 1 304 (Or.inl ⟨by norm_num, by norm_num⟩)]; exact v3
    · have a := Nat.eq_of_beq_eq_true a
      subst a
      have j0 : j = 0 := by have := (List.getElem?_eq_some_iff.mp hg).1; have : j < 1 := this; omega
      subst j0
      have t0 := T.tco0 hn
      refine ⟨_, _, _, (Option.some.inj hg).symm, Or.inl t0, fun _ => Or.inl (by rw [ev_dim]; exact capw_zero T hn hS), fun h => by rw [t0] at h; norm_num at h, ?_, cnt (Or.inr (Or.inr (Or.inr rfl)))⟩
      rw [T.made n hn 3 440 rfl, show headsOf 3 = heads3 from rfl]
      simp only [partOut, heads3, numbered, List.sum_cons, List.sum_nil, add_zero, hd_cnt]

end

section
variable (D : DataOk) {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N : Net row x S) (hrow : ∀ n, 3 ≤ n → RowBase (row n))
  (hbef : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v)) {tok : ℕ → Tok} (T : Trace tok (sigN x) S) {n : ℕ} (hn : 3 ≤ n)
  (hS : ∀ m, 3 ≤ m → m ≤ n → Site (sigN x m)) (h11 : (tok n).fam ≠ M.fBD) {l : ℕ} (h2 : l < 22) (e : l % 2 = 1)
include D N hrow hbef T hn hS h11 h2 e

/-- **An attention part in the machine's arithmetic gives the exact stream**, at every position of a run. -/
theorem att_exact {A : Arith} {x' y' : Col} {c : ℕ → ℕ → RRow → ℚ} {F F' : ℕ → ℕ → St} (hx : ∀ s, s < 1408 → x' s = x n l s)
    (hc : ∀ k, 1 ≤ k → k < 4 → ∀ j h, (hd l)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c k j r = rdot (x (n - k) l) r.es ∧ Short (c k j r))
    (hK : ∀ j w, Kept l j w (S l j w (n - 1)) (F j w)) (R : AttRun A (hd l) x' y' c F F') :
    (∀ s, s < 1408 → y' s = x n (l + 1) s) ∧ (∀ j h, (hd l)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c 0 j r = rdot (x n l) r.es ∧ Short (c 0 j r)) ∧
      ∀ j w, Kept l j w (S l j w n) (F' j w) :=
  att_at D N hrow hbef hn h2 e (heads_site T hn hS h11 l) (by rw [plainTau_site T hn hS]; exact (hS n hn le_rfl).ready) (Or.inl (tau_site T hn hS)) hx hc hK R

end

end Chip
