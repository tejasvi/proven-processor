/-
Chip.Extend: a run of the eleven layers up to a position can be continued for ever, with any rule for the next token.  So runs exist, and a run that ends (because
the machine stops and text follows) is the front of an endless one.
-/
import Chip.Net

open scoped BigOperators

namespace Chip

/-! ### an attention part sees only the last four positions -/

section
variable {x x' : ℕ → Col} {n : ℕ} (h : ∀ k, k < 4 → x (n - k) = x' (n - k))
include h

theorem chan_congr (r : RRow) : chan x n r = chan x' n r := by
  have h0 := h 0 (by omega)
  rw [Nat.sub_zero] at h0
  unfold chan; rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]
theorem onR_congr (rs : List RRow) : onR x n rs = onR x' n rs := by
  unfold onR; simp only [chan_congr h]
theorem newR_congr (rs : List RRow) (c : ℕ) : newR x n rs c = newR x' n rs c := by
  unfold newR; split
  · rfl
  · rw [chan_congr h]
theorem stepR_congr (g : List RRow) (w : ℕ) (S : St) : stepR x n g w S = stepR x' n g w S := by
  have h0 := h 0 (by omega)
  rw [Nat.sub_zero] at h0
  funext r c
  unfold stepR; rw [onR_congr h, newR_congr h, h0]
theorem addR_congr (g : List RRow) (w : ℕ) (S : St) (s : ℕ) : addR x n g w S s = addR x' n g w S s := by
  have h0 := h 0 (by omega)
  rw [Nat.sub_zero] at h0
  unfold addR; rw [onR_congr h, h0]
theorem attR_congr (hs : List (List RRow)) (S : ℕ → ℕ → St) (s : ℕ) : attR x n hs S s = attR x' n hs S s := by
  unfold attR; simp only [addR_congr h]

end

/-! ### one more position -/

/-- the streams at position `n` from those before it (`hist`), the states before it (`st`) and the row of its token -/
def nextX (hist : ℕ → ℕ → Col) (st : ℕ → ℕ → ℕ → St) (n : ℕ) (r : Col) : ℕ → Col
  | 0 => r
  | 1 => r
  | l + 2 =>
    let y := nextX hist st n r (l + 1)
    let z : ℕ → Col := fun m => if m = n then y else hist m (l + 1)
    if (l + 1) % 2 = 0 then fun s => y s + rawMlp (ff (l + 1)) y s
    else fun s => y s + attR z n (hd (l + 1)) (fun j w => stepR z n ((hd (l + 1)).getD j []) w (st (l + 1) j w)) s

theorem nextX_even (hist : ℕ → ℕ → Col) (st : ℕ → ℕ → ℕ → St) (n : ℕ) (r : Col) (l : ℕ) (e : (l + 1) % 2 = 0) (s : ℕ) :
    nextX hist st n r (l + 2) s = nextX hist st n r (l + 1) s + rawMlp (ff (l + 1)) (nextX hist st n r (l + 1)) s := by
  simp only [nextX, e, ite_true]
theorem nextX_odd (hist : ℕ → ℕ → Col) (st : ℕ → ℕ → ℕ → St) (n : ℕ) (r : Col) (l : ℕ) (e : ¬(l + 1) % 2 = 0) (s : ℕ) :
    nextX hist st n r (l + 2) s = nextX hist st n r (l + 1) s + attR (fun m => if m = n then nextX hist st n r (l + 1) else hist m (l + 1)) n (hd (l + 1))
      (fun j w => stepR (fun m => if m = n then nextX hist st n r (l + 1) else hist m (l + 1)) n ((hd (l + 1)).getD j []) w (st (l + 1) j w)) s := by
  simp only [nextX, e, ite_false]

/-- the states after position `n` -/
def nextS (hist : ℕ → ℕ → Col) (st : ℕ → ℕ → ℕ → St) (n : ℕ) (r : Col) (l j w : ℕ) : St :=
  stepR (fun m => if m = n then nextX hist st n r l else hist m l) n ((hd l).getD j []) w (st l j w)

section
variable (V : ℕ → Col) (pick : ℕ → (ℕ → Col) → ℕ) (N : ℕ) (x : ℕ → ℕ → Col) (S : States)

/-- the streams and the last states after `k` more positions; the token of position `n` is `pick n` of the streams at `n - 1`, its row is `V` of it -/
def runX : ℕ → (ℕ → ℕ → Col) × (ℕ → ℕ → ℕ → St)
  | 0 => (x, fun l j w => S l j w N)
  | k + 1 =>
    let p := runX k
    let r := V (pick (N + k + 1) (p.1 (N + k)))
    (fun m => if m = N + k + 1 then nextX p.1 p.2 (N + k + 1) r else p.1 m, nextS p.1 p.2 (N + k + 1) r)

/-- the endless streams and states -/
def endX (m : ℕ) : ℕ → Col := (runX V pick N x S (m - N)).1 m
def endS : States := fun l j w m => if m ≤ N then S l j w m else (runX V pick N x S (m - N)).2 l j w

theorem runX_stable (k m : ℕ) (hm : m ≤ N + k) : (runX V pick N x S k).1 m = endX V pick N x S m := by
  induction k with
  | zero => unfold endX; rw [show m - N = 0 by omega]
  | succ k ih =>
    by_cases h : m = N + k + 1
    · unfold endX; rw [show m - N = k + 1 by omega]
    · rw [← ih (by omega)]
      show (if m = N + k + 1 then _ else (runX V pick N x S k).1 m) = _
      rw [ite_eq_right h]

theorem runX_state (k l j w : ℕ) : (runX V pick N x S k).2 l j w = endS V pick N x S l j w (N + k) := by
  unfold endS
  cases k with
  | zero => rw [ite_eq_left (by omega)]; rfl
  | succ k => rw [ite_eq_right (by omega), show N + (k + 1) - N = k + 1 by omega]

theorem endX_old {m : ℕ} (hm : m ≤ N) : endX V pick N x S m = x m := by unfold endX; rw [show m - N = 0 by omega]; rfl
theorem endS_old {m : ℕ} (hm : m ≤ N) (l j w : ℕ) : endS V pick N x S l j w m = S l j w m := by unfold endS; rw [ite_eq_left hm]

/-- a new position obeys the rules of the layers -/
theorem end_at (k : ℕ) (h2 : 2 ≤ N) : At (V (pick (N + k + 1) (endX V pick N x S (N + k)))) (endX V pick N x S) (endS V pick N x S) (N + k + 1) := by
  set X := endX V pick N x S with hX
  set Q := endS V pick N x S with hQ
  set p := runX V pick N x S k with hp
  set n := N + k + 1 with hn
  set r := V (pick n (X (N + k))) with hr
  have old : ∀ m, m ≤ N + k → p.1 m = X m := fun m hm => runX_stable V pick N x S k m hm
  have now : X n = nextX p.1 p.2 n r := by
    rw [hX, ← runX_stable V pick N x S (k + 1) n (by omega)]
    show (if n = N + k + 1 then nextX p.1 p.2 (N + k + 1) (V (pick (N + k + 1) (p.1 (N + k)))) else p.1 n) = _
    rw [ite_eq_left hn, old _ le_rfl]
  have z : ∀ l, ∀ i, i < 4 → (fun m => if m = n then nextX p.1 p.2 n r l else p.1 m l) (n - i) = (fun m => X m l) (n - i) := by
    intro l i hi
    by_cases h0 : i = 0
    · subst h0; simp only [Nat.sub_zero, ite_true, now]
    · simp only [ite_eq_right (show ¬n - i = n by omega), old (n - i) (by omega)]
  have st : ∀ l j w, Q l j w n = stepR (fun m => X m l) n ((hd l).getD j []) w (Q l j w (n - 1)) := by
    intro l j w
    rw [hQ, ← show N + (k + 1) = n by omega, ← runX_state V pick N x S (k + 1) l j w]
    show nextS p.1 p.2 (N + k + 1) (V (pick (N + k + 1) (p.1 (N + k)))) l j w = _
    rw [old _ le_rfl]
    unfold nextS
    rw [show N + (k + 1) = n by omega, ← hn, stepR_congr (x := fun m => if m = n then nextX p.1 p.2 n r l else p.1 m l) (x' := fun m => X m l) (z l),
      runX_state V pick N x S k l j w, show n - 1 = N + k by omega]
  refine ⟨fun s => by rw [now]; rfl, fun l h1 h2 e s => ?_, fun l h2 e s => ?_, fun l j h hh w hw _ => ?_⟩
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [now, nextX_even _ _ _ _ _ e]
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have e1 : X n (l' + 1 + 1) s = nextX p.1 p.2 n r (l' + 1) s + attR (fun m => if m = n then nextX p.1 p.2 n r (l' + 1) else p.1 m (l' + 1)) n (hd (l' + 1))
        (fun j w => stepR (fun m => if m = n then nextX p.1 p.2 n r (l' + 1) else p.1 m (l' + 1)) n ((hd (l' + 1)).getD j []) w (p.2 (l' + 1) j w)) s := by
      rw [now, nextX_odd _ _ _ _ _ (by omega)]
    have e2 : (fun j w => stepR (fun m => if m = n then nextX p.1 p.2 n r (l' + 1) else p.1 m (l' + 1)) n ((hd (l' + 1)).getD j []) w (p.2 (l' + 1) j w)) =
        fun j w => Q (l' + 1) j w n := by
      funext j w
      rw [st, stepR_congr (x := fun m => if m = n then nextX p.1 p.2 n r (l' + 1) else p.1 m (l' + 1)) (x' := fun m => X m (l' + 1)) (z (l' + 1)),
        runX_state V pick N x S k, show n - 1 = N + k by omega]
    rw [e1, e2, attR_congr (x := fun m => if m = n then nextX p.1 p.2 n r (l' + 1) else p.1 m (l' + 1)) (x' := fun m => X m (l' + 1)) (z (l' + 1)), now]
  · rw [st, List.getD_eq_getElem?_getD, hh]; rfl

end

/-- Any run up to position `N` is the front of an endless run in which the token of every later position is `pick` of the streams one position before. -/
theorem run_on (V : ℕ → Col) (pick : ℕ → (ℕ → Col) → ℕ) {N : ℕ} (h2 : 2 ≤ N) {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : NetTo N (fun n => V (ids n)) x S) :
    ∃ (ids' : ℕ → ℕ) (x' : ℕ → ℕ → Col) (S' : States), Net (fun n => V (ids' n)) x' S' ∧
      (∀ n, n ≤ N → ids' n = ids n ∧ x' n = x n ∧ ∀ l j w, S' l j w n = S l j w n) ∧ ∀ n, N ≤ n → ids' (n + 1) = pick (n + 1) (x' n) := by
  set X := endX V pick N x S with hX
  set Q := endS V pick N x S with hQ
  have xo : ∀ m, m ≤ N → X m = x m := fun m hm => endX_old V pick N x S hm
  have so : ∀ m, m ≤ N → ∀ l j w, Q l j w m = S l j w m := fun m hm => endS_old V pick N x S hm
  refine ⟨fun n => if n ≤ N then ids n else pick n (X (n - 1)), X, Q, ⟨fun n hn => ?_, fun n hn => ?_⟩, fun n hn => ⟨ite_eq_left hn, xo n hn, so n hn⟩, fun n hn => ?_⟩
  · simp only [ite_eq_left (show n ≤ N by omega)]
    rcases R.before n hn with h | h
    · exact Or.inl fun l s => by rw [xo n (by omega)]; exact h l s
    · right; rw [xo n (by omega)]; exact h
  · by_cases h : n ≤ N
    · simp only [ite_eq_left h]
      have A := R.at' n hn h
      have z : ∀ l, ∀ i, i < 4 → (fun m => X m l) (n - i) = (fun m => x m l) (n - i) := fun l i _ => by simp only [xo (n - i) (by omega)]
      refine ⟨fun s => by rw [xo n h]; exact A.emb s, fun l h1 h2 e s => by rw [xo n h]; exact A.ff l h1 h2 e s, fun l h2 e s => ?_, fun l j g hg w hw hk => ?_⟩
      · rw [attR_congr (x := fun m => X m l) (x' := fun m => x m l) (z l), xo n h, A.att l h2 e s]
        simp only [so n h]
      · rw [stepR_congr (x := fun m => X m l) (x' := fun m => x m l) (z l), so n h, so (n - 1) (by omega)]; exact A.state l j g hg w hw hk
    · simp only [ite_eq_right h]
      obtain ⟨k, rfl⟩ : ∃ k, n = N + k + 1 := ⟨n - N - 1, by omega⟩
      exact end_at V pick N x S k h2
  · simp only [ite_eq_right (show ¬n + 1 ≤ N by omega), Nat.add_sub_cancel]

end Chip
