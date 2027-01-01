/-
Chip.ChatDialog: a whole chat with the machine inside the language model, token by token, in exact arithmetic.  The language model writes text; when it closes a tool call, the start token follows, and the machine runs from where it last
stopped, with the text of the call in its text buffer; what it prints comes as ordinary text; its end mark is followed by a new line; then the language model goes on.
-/
import Chip.ChatPlace

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the chat as it should be -/

/-- who writes the next token of a chat -/
inductive Turn
  /-- the language model; the machine waits in the state `s`, and `c` was caught of the text -/
  | model (s : M.State) (c : Caught)
  /-- the start token, because a tool call was closed -/
  | start (s : M.State) (c : Caught)
  /-- the machine, with the record of the instruction at its program counter -/
  | machine (s : M.State) (c : Caught)
  /-- the character `q`, which the machine has just printed, as a token of the text -/
  | char (s : M.State) (c : Caught) (q : ℕ)
  /-- a new line, because the run has ended -/
  | line (s : M.State) (c : Caught)

/-- the memories that the program of the machine reads: its code, its read-only data, and the text buffer with the text of the call -/
def Caught.env (c : Caught) (E : M.Env) : M.Env := { E with text := c.text }

/-- **A chat with the machine.**  `Dialog txt E s0 c0 w t`: from a beginning where the machine waits in the state `s0`, the tokens `w` were written, and `t` says who writes next. -/
inductive Dialog (txt : ℕ → ℕ) (E : M.Env) (s0 : M.State) (c0 : Caught) : List ℕ → Turn → Prop
  | begin : Dialog txt E s0 c0 [] (.model s0 c0)
  /-- the language model writes any token of the text -/
  | word {w : List ℕ} {s : M.State} {c : Caught} {q : ℕ} (h : Dialog txt E s0 c0 w (.model s c)) (text : q < 248320) (other : q ≠ qClose) : Dialog txt E s0 c0 (w ++ [q]) (.model s (c.add txt q))
  /-- or the one that closes a tool call; then the start token follows -/
  | close {w : List ℕ} {s : M.State} {c : Caught} (h : Dialog txt E s0 c0 w (.model s c)) : Dialog txt E s0 c0 (w ++ [qClose]) (.start s (c.add txt qClose))
  | start {w : List ℕ} {s : M.State} {c : Caught} (h : Dialog txt E s0 c0 w (.start s c)) : Dialog txt E s0 c0 (w ++ [idOf ⟨M.fGO, 0⟩]) (.machine s c)
  /-- one step of the machine: the record of the instruction -/
  | step {w : List ℕ} {s s' : M.State} {c : Caught} {r : M.Step} (h : Dialog txt E s0 c0 w (.machine s c)) (hr : M.stepM (c.env E) s = some r) (hn : r.next = some s') :
      Dialog txt E s0 c0 (w ++ r.toks.map idOf) (.machine s' c)
  /-- an instruction that prints the character `q`: a token of the machine, and then the character -/
  | print {w : List ℕ} {s : M.State} {c : Caught} {q : ℕ} (h : Dialog txt E s0 c0 w (.machine s c)) (hp : Prints (c.env E) s q) : Dialog txt E s0 c0 (w ++ [idOf ⟨M.fBYTE, q⟩]) (.char s.next c q)
  | char {w : List ℕ} {s : M.State} {c : Caught} {q : ℕ} (h : Dialog txt E s0 c0 w (.char s c q)) (hq : q < 260) : Dialog txt E s0 c0 (w ++ [charTok q]) (.machine s c)
  /-- an instruction that ends the run, and then a new line -/
  | stop {w : List ℕ} {s : M.State} {c : Caught} {r : M.Step} (h : Dialog txt E s0 c0 w (.machine s c)) (hr : M.stepM (c.env E) s = some r) (hn : r.next = none) :
      Dialog txt E s0 c0 (w ++ r.toks.map idOf) (.line s.next c)
  | line {w : List ℕ} {s : M.State} {c : Caught} (h : Dialog txt E s0 c0 w (.line s c)) : Dialog txt E s0 c0 (w ++ [charTok 10]) (.model s c)

/-- the state of the machine at a turn -/
def Turn.state : Turn → M.State
  | .model s _ => s
  | .start s _ => s
  | .machine s _ => s
  | .char s _ _ => s
  | .line s _ => s

/-- **The code that a chat uses**: at every turn that the tokens `ids` reach, up to position `N`, the word at the program counter is one of the covered operations.  So it is asked of every instruction that the machine executes, and of the one
where it waits.  Of the other words of the code memory nothing is asked. -/
def CodeCovered (txt : ℕ → ℕ) (E : M.Env) (s0 : M.State) (c0 : Caught) (N : ℕ) (ids : ℕ → ℕ) : Prop :=
  ∀ w t, Dialog txt E s0 c0 w t → w.length + 2 ≤ N → (∀ i, i < w.length → w[i]? = some (ids (i + 3))) → M.opOf (E.rom t.state.pc) ∈ runOps

/-- So a program is covered whose code memory holds only covered operations and empty words.  (An empty word is the illegal instruction, at which the machine stops with a fault.) -/
theorem CodeCovered.of_words {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {N : ℕ} {ids : ℕ → ℕ} (h : ∀ i, i < 65536 → E.rom i = 0 ∨ M.opOf (E.rom i) ∈ runOps) : CodeCovered txt E s0 c0 N ids := fun _ t _ _ _ => by
  rcases h t.state.pc (Nat.mod_lt _ (by norm_num)) with h | h
  · rw [h]; decide
  · exact h

/-! ### what the states hold at each turn -/

/-- Behind position `n` the machine waits: the states hold its state `s` and what was caught of the text; the run flag is off, or was never written; and the counters of a record stand at 0, or were never written. -/
structure Waits (E : M.Env) (s : M.State) (c : Caught) (S : States) (n : ℕ) : Prop where
  loaded : Loaded (c.env E) s (shiftS n S)
  caught : Catching c S n
  anchor : s.anchor < 65536
  count : s.n ≤ 63
  off : (∀ i, S 1 4 0 n 0 i = 0) ∨ ∀ i, S 1 4 0 n 0 i = bitRow 1 0 i
  still : ∃ far, Zeroed far S n

theorem Waits.steady {E : M.Env} {s : M.State} {c : Caught} {S : States} {n : ℕ} (W : Waits E s c S n) : ∃ far, Steady E s c S n far := by
  obtain ⟨far, Z⟩ := W.still
  exact ⟨far, W.loaded, W.caught, W.anchor, W.count, Z, false, W.off.imp (fun h => ⟨rfl, h⟩) id⟩

/-- Behind position `p` the machine runs from the state `s`: the states hold it, and at position `p + 1` stands the start token, or a character that the machine has just printed. -/
structure RunsFrom (E : M.Env) (s : M.State) (ids : ℕ → ℕ) (S : States) (p : ℕ) : Prop where
  loaded : Loaded E s (shiftS p S)
  begins : Begins (fun n => ids (n + (p - 2))) (shiftS p S)
  anchor : s.anchor < 65536
  count : s.n ≤ 63

/-- the open call is as long as the number of its tokens says -/
def CallIs (ids : ℕ → ℕ) (c : Caught) (n : ℕ) : Prop :=
  c.on = true → ∃ a, 2 < a ∧ a ≤ n ∧ ids a = qOpen ∧ (∀ i, a < i → i ≤ n → ids i ≠ qOpen ∧ ids i ≠ qClose) ∧ c.count = n - a

/-- the open call is as long as the number of its tokens says, or the row of the count is empty -/
def CallOpen (ids : ℕ → ℕ) (c : Caught) (S : States) (n : ℕ) : Prop := CallIs ids c n ∨ c.on = true ∧ ∀ i, S 3 0 0 n 0 i = 0

/-- what holds behind position `n` of a chat in each of the five cases; `N` is the last position that is looked at -/
def Turn.Holds (E : M.Env) (N : ℕ) (ids : ℕ → ℕ) (S : States) (n : ℕ) : Turn → Prop
  | .model s c => Waits E s c S n ∧ CallOpen ids c S n ∧ (n < N → ids (n + 1) < 248320)
  | .start s c => Waits E s c S n ∧ c.on = false ∧ (n < N → ids (n + 1) = idOf ⟨M.fGO, 0⟩)
  | .machine s c => ∃ (p : ℕ) (s1 : M.State) (l : List Tok), 2 ≤ p ∧ RunsFrom (c.env E) s1 ids S p ∧ Catching c S p ∧ c.on = false ∧ Said (c.env E) s1 l s ∧ n = p + 1 + l.length
  | .char s c q => Catching c S n ∧ c.on = false ∧ (n < N → q < 260 ∧ ids (n + 1) = charTok q ∧ RunsFrom (c.env E) s ids S n)
  | .line s c => Waits E s c S n ∧ c.on = false ∧ (n < N → ids (n + 1) = charTok 10)

/-- what the code columns say at a token, for each of the five cases of the turn behind it: nothing where the language model writes, and otherwise the next token -/
def Turn.Says (q : ℕ) (σ : Val) : Turn → Prop
  | .model _ _ => q < 248320 ∧ ∀ i, i < 21 → evS σ (exitU i) = 0
  | .start _ _ => Tells σ ⟨M.fGO, 0⟩
  | .machine _ _ => ∃ t, Known t ∧ Tells σ t
  | .char _ _ p => Tells σ ⟨20, p⟩
  | .line _ _ => Tells σ ⟨20, 10⟩

/-! ### one turn after the other -/

/-- the last token of a record that ends a run is the end mark -/
theorem ends_halt {E : M.Env} {s : M.State} {r : M.Step} (hr : M.stepM E s = some r) (hn : r.next = none) {t : Tok} (ht : r.toks[r.toks.length - 1]? = some t) : t.fam = M.fHALT := by
  have hb : M.step E s = some r := by
    rcases M.stepM_cases hr with hb | ⟨_, _, v, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hb
    · rw [finish_next] at hn; simp at hn
    · rw [finishDiv_next] at hn; simp at hn
  have K := M.step_rec hb
  cases K with
  | fault c _ => simp [M.faultRec] at ht; rw [← ht]
  | halt _ _ => simp at ht; rw [← ht]
  | _ => simp at hn

/-- a code of a character names it: it is one of the 260 that have a token, or the program stops with an error -/
theorem ChatNext.shown {y : Col} {p : ℕ} (h : Codes y 20 p) (hp : p < 65536) {i j : ℕ} (hn : ChatNext y i j) : p < 260 ∧ j = charTok p := by
  have lt : p < 260 := by
    unfold ChatNext at hn
    rw [h.read (by norm_num) hp] at hn
    have hn : codeTok 20 p = some j := hn
    unfold codeTok at hn
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl] at hn
    by_contra hc
    rw [ite_eq_right hc] at hn; simp at hn
  exact ⟨lt, hn.char h lt⟩

theorem same_snoc {w : List ℕ} {e q : ℕ} {ids : ℕ → ℕ} (len : w.length + 2 = e) (same : ∀ i, i + 3 ≤ e → w[i]? = some (ids (i + 3))) (hq : ids (e + 1) = q) : ∀ i, i + 3 ≤ e + 1 → (w ++ [q])[i]? = some (ids (i + 3)) := by
  intro i hi
  by_cases h : i + 3 ≤ e
  · rw [List.getElem?_append_left (by omega)]; exact same i h
  · have hi' : i = w.length := by omega
    subst hi'
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, show w.length + 3 = e + 1 by omega, hq]; rfl

theorem same_append {w : List ℕ} {e m : ℕ} {ids : ℕ → ℕ} {r : List Tok} (len : w.length + 2 = e) (same : ∀ i, i + 3 ≤ e → w[i]? = some (ids (i + 3))) (hr : ∀ i t, r[i]? = some t → e + 1 + i ≤ m → ids (e + 1 + i) = idOf t)
    (hm : m ≤ e + r.length) : ∀ i, i + 3 ≤ m → (w ++ r.map idOf)[i]? = some (ids (i + 3)) := by
  intro i hi
  by_cases h : i + 3 ≤ e
  · rw [List.getElem?_append_left (by omega)]; exact same i h
  · obtain ⟨k, rfl⟩ : ∃ k, i = w.length + k := ⟨i - w.length, by omega⟩
    have hk : k < r.length := by omega
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hk]
    have := hr k r[k] (List.getElem?_eq_getElem hk) (by omega)
    rw [show w.length + k + 3 = e + 1 + k by omega, this]; rfl

theorem CallIs.add {txt ids : ℕ → ℕ} {c : Caught} {n : ℕ} (h : CallIs ids c n) (h2 : 2 ≤ n) : CallIs ids (c.add txt (ids (n + 1))) (n + 1) := by
  intro on
  by_cases e1 : ids (n + 1) = qOpen
  · refine ⟨n + 1, by omega, le_rfl, e1, fun i a b => absurd b (by omega), ?_⟩
    unfold Caught.add; rw [ite_eq_left e1]; show 0 = n + 1 - (n + 1); omega
  by_cases e2 : ids (n + 1) = qClose
  · unfold Caught.add at on; rw [ite_eq_right e1, ite_eq_left e2] at on; simp at on
  by_cases e3 : c.on = true
  · obtain ⟨a, h1, h2, h3, h4, h5⟩ := h e3
    refine ⟨a, h1, by omega, h3, fun i a b => ?_, ?_⟩
    · by_cases hi : i ≤ n
      · exact h4 i a hi
      · obtain rfl : i = n + 1 := by omega
        exact ⟨e1, e2⟩
    · unfold Caught.add; rw [ite_eq_right e1, ite_eq_right e2, ite_eq_left e3]; show c.count + 1 = n + 1 - a; omega
  · unfold Caught.add at on; rw [ite_eq_right e1, ite_eq_right e2, ite_eq_right e3] at on; exact absurd on e3

theorem CallIs.short {ids : ℕ → ℕ} {N : ℕ} {c : Caught} {n : ℕ} (h : CallIs ids c n) (calls : ShortCalls ids 2 N) (hN : n ≤ N) (on : c.on = true) : c.count ≤ 80 := by
  obtain ⟨a, h1, h2, h3, h4, h5⟩ := h on
  by_cases e : a = n
  · omega
  · have := calls a n h1 (by omega) hN h3 h4; omega

/-- the count of an open call at the next token: at most 80, or the row is empty -/
theorem CallOpen.short {txt ids : ℕ → ℕ} {N : ℕ} {c : Caught} {S : States} {n : ℕ} (h : CallOpen ids c S n) (h2 : 2 ≤ n) (calls : ShortCalls ids 2 N) (hN : n + 1 ≤ N) (on : (c.add txt (ids (n + 1))).on = true) :
    (c.add txt (ids (n + 1))).count ≤ 80 ∨ ids (n + 1) ≠ qOpen ∧ ∀ i, S 3 0 0 n 0 i = 0 := by
  rcases h with h | ⟨_, z⟩
  · exact Or.inl ((h.add h2).short calls hN on)
  · by_cases e : ids (n + 1) = qOpen
    · left; unfold Caught.add; rw [ite_eq_left e]; exact Nat.zero_le _
    · exact Or.inr ⟨e, z⟩

theorem CallOpen.add {txt ids : ℕ → ℕ} {σ : Vals} {c : Caught} {S : States} {n : ℕ} (h : CallOpen ids c S n) (h2 : 2 ≤ n) (H : TextAt txt σ S (n + 1) (ids (n + 1))) : CallOpen ids (c.add txt (ids (n + 1))) S (n + 1) := by
  rcases h with h | ⟨on, z⟩
  · exact Or.inl (h.add h2)
  by_cases e1 : ids (n + 1) = qOpen
  · refine Or.inl fun _ => ⟨n + 1, by omega, le_rfl, e1, fun i a b => absurd b (by omega), ?_⟩
    unfold Caught.add; rw [ite_eq_left e1]; show 0 = n + 1 - (n + 1); omega
  by_cases e2 : ids (n + 1) = qClose
  · refine Or.inl fun h => ?_
    unfold Caught.add at h; rw [ite_eq_right e1, ite_eq_left e2] at h; simp at h
  · refine Or.inr ⟨?_, H.capZero e1 z⟩
    unfold Caught.add; rw [ite_eq_right e1, ite_eq_right e2, ite_eq_left on]

/-- a run does not touch what was caught -/
theorem Leaves.catching {E : M.Env} {s : M.State} {c : Caught} {y : ℕ → ℕ → Col} {S : States} {p m : ℕ} {b : Bool} (Lv : Leaves E s y (shiftS p S) m b) (Ca : Catching c S p) (on : c.on = false) : Catching c S (m + p - 2) := by
  have f : ∀ i, S 1 5 0 (m + p - 2) 0 i = S 1 5 0 p 0 i := fun i => by have := Lv.flag i; rw [shiftS_two] at this; exact this
  exact ⟨by simp only [f]; exact Ca.flag, fun h => by rw [on] at h; simp at h, Ca.small, Ca.edge⟩

/-- behind the end mark the machine waits -/
theorem Leaves.waits {E : M.Env} {s : M.State} {c : Caught} {y : ℕ → ℕ → Col} {S : States} {p m : ℕ} (p2 : 2 ≤ p) (m2 : 2 ≤ m) (Lv : Leaves (c.env E) s y (shiftS p S) m false) (Ca : Catching c S p) (on : c.on = false) :
    Waits E s c S (m + p - 2) where
  loaded := by have := Lv.rests.loaded; rwa [shiftS_shiftS m2 p2] at this
  caught := Lv.catching Ca on
  anchor := Lv.rests.anchor
  count := Lv.rests.count
  off := Or.inr fun i => by have := Lv.run i; simp only [Bool.false_eq_true, ite_false] at this; exact this
  still := ⟨false, zeroed_reset Lv.fresh.1 Lv.fresh.2⟩

/-- behind a token that prints a character the machine runs on, when the character follows -/
theorem Leaves.runs_from {E : M.Env} {s : M.State} {c : Caught} {y : ℕ → ℕ → Col} {S : States} {ids : ℕ → ℕ} {p m q : ℕ} (p2 : 2 ≤ p) (m2 : 2 ≤ m) (Lv : Leaves E s y (shiftS p S) m true) (Ca : Catching c S p) (on : c.on = false)
    (hq : q < 260) (hc : ids (m + p - 2 + 1) = charTok q) : RunsFrom E s ids S (m + p - 2) where
  loaded := by have := Lv.rests.loaded; rwa [shiftS_shiftS m2 p2] at this
  begins := by
    obtain ⟨_, lt, n1, n2⟩ := echo_charTok hq
    have e : ids (3 + (m + p - 2 - 2)) = charTok q := by rw [show 3 + (m + p - 2 - 2) = m + p - 2 + 1 by omega]; exact hc
    refine Or.inr ⟨by show ids (3 + (m + p - 2 - 2)) < _; rw [e]; exact lt, by show ids (3 + (m + p - 2 - 2)) ≠ _ ∧ ids (3 + (m + p - 2 - 2)) ≠ _; rw [e]; exact ⟨n1, n2⟩, fun i => ?_, ?_, ?_, ?_⟩
    · rw [shiftS_two]; have := Lv.run i; rw [ite_eq_left rfl] at this; exact this
    · unfold Closed; simp only [shiftS_two]; exact (Lv.catching Ca on).closed on
    · rw [shiftS_two]; exact Lv.fresh.1
    · rw [shiftS_two]; exact Lv.fresh.2
  anchor := Lv.rests.anchor
  count := Lv.rests.count

/-- **How far a chat is**: behind position `e` the tokens are a chat with the machine, and the states hold what the next turn needs. -/
structure Reached (txt : ℕ → ℕ) (E : M.Env) (s0 : M.State) (c0 : Caught) (N : ℕ) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (S : States) (e : ℕ) (w : List ℕ) (t : Turn) : Prop where
  dialog : Dialog txt E s0 c0 w t
  len : w.length + 2 = e
  same : ∀ i, i + 3 ≤ e → w[i]? = some (ids (i + 3))
  holds : t.Holds E N ids S e
  place : 3 ≤ e → Standing ids x S e
  spoken : 3 ≤ e → t.Says (ids e) (sigN x e)

/-- the word at the program counter of a turn that is reached -/
theorem CodeCovered.at {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {N : ℕ} {ids : ℕ → ℕ} (code : CodeCovered txt E s0 c0 N ids) {e : ℕ} {w : List ℕ} {t : Turn} (dlg : Dialog txt E s0 c0 w t) (len : w.length + 2 = e)
    (same : ∀ i, i + 3 ≤ e → w[i]? = some (ids (i + 3))) (he : e ≤ N) : M.opOf (E.rom t.state.pc) ∈ runOps := code w t dlg (by omega) fun i hi => same i (by omega)

section
variable {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Chats txt N ids x S)
include R

variable {E : M.Env}

/-- **One token of the text while the machine waits**: it waits behind it too; and the next token is the language model's own, or the start token if this one closes a tool call. -/
theorem Waits.word {s : M.State} {c : Caught} {e : ℕ} (h2 : 2 ≤ e) (W : Waits E s c S e) (hop : M.opOf (E.rom s.pc) ∈ runOps) (hq : ids (e + 1) < 248320) (short : (c.add txt (ids (e + 1))).on = true → (c.add txt (ids (e + 1))).count ≤ 80 ∨ ids (e + 1) ≠ qOpen ∧ ∀ i, S 3 0 0 e 0 i = 0) :
    Waits E s (c.add txt (ids (e + 1))) S (e + 1) ∧ (ids (e + 1) ≠ qClose → e + 1 < N → ids (e + 2) < 248320) ∧ (ids (e + 1) = qClose → e + 1 < N → ids (e + 2) = idOf ⟨M.fGO, 0⟩) ∧ Standing ids x S (e + 1) ∧
      (ids (e + 1) ≠ qClose → ∀ i, i < 21 → evS (sigN x (e + 1)) (exitU i) = 0) ∧ (ids (e + 1) = qClose → Tells (sigN x (e + 1)) ⟨M.fGO, 0⟩) := by
  have H := R.textAt (n := e + 1) (by omega) hq
  have Rd := R.reading (n := e + 1) (by omega)
  obtain ⟨far, Y⟩ := W.steady
  obtain ⟨Y', I, sh, fl⟩ := Y.text R h2 hop hq short
  have stay : S 1 4 0 (e + 1) = S 1 4 0 e :=
    H.kept (l := 1) (j := 4) (x := 0) (v := regVH 1 (fun _ => isGO) (isGO ++ isHALT) fun _ => 437) rfl rfl rfl (g := isGO ++ isHALT) rfl (by decide)
  obtain ⟨a, b⟩ := H.says Rd I hop W.off
  refine ⟨⟨Y'.loaded, Y'.caught, W.anchor, W.count, by rw [stay]; exact W.off, ⟨far, Y'.still⟩⟩, fun ne h => ?_, fun eq h => ?_, ⟨sh, ?_, Or.inr ⟨⟨_, s, far, I, hop⟩, fl, Or.inl hq⟩⟩, a, b⟩
  · exact ((R.next (e + 1) (by omega) h).silent fun i hi => by rw [net_codes R.net R.exist (by omega) i hi, a ne i hi]; norm_num).2
  · exact (R.next (e + 1) (by omega) h).machine (R.tells (by omega) (b eq)) (by decide)
  · by_cases e1 : ids (e + 1) = qClose
    · exact Or.inr ⟨⟨M.fGO, 0⟩, by decide, by norm_num, b e1⟩
    · exact Or.inl ⟨hq, a e1⟩

/-- the tokens of a record, as far as they are known -/
theorem record_tokens {s : M.State} {c : Caught} {p : ℕ} {s1 : M.State} {l : List Tok} (p2 : 2 ≤ p) (Rd : RunsFrom (c.env E) s1 ids S p) (Sd : Said (c.env E) s1 l s) (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM (c.env E) s = some r) {m : ℕ}
    (_ : p + 1 + l.length ≤ m) (h2 : m ≤ N) (h3 : m ≤ p + 1 + l.length + r.toks.length) : ∀ i t, r.toks[i]? = some t → p + 1 + l.length + 1 + i ≤ m → ids (p + 1 + l.length + 1 + i) = idOf t := by
  intro i t ht hi
  have := (stretch_steps (R.from p2) Rd.loaded Rd.begins Rd.anchor Rd.count Sd hop hr (p := m - (p - 2)) (by omega) (by omega) (by rw [List.length_append]; omega)).2 (l.length + i) t
    (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact ht) (by omega)
  rwa [show 4 + (l.length + i) + (p - 2) = p + 1 + l.length + 1 + i by omega] at this

variable {s0 : M.State} {c0 : Caught} (code : CodeCovered txt E s0 c0 N ids)
include code

/-- the turn of the machine: an instruction that prints a character … -/
theorem machine_prints {w : List ℕ} {s : M.State} {c : Caught} {p : ℕ} {s1 : M.State} {l : List Tok} (p2 : 2 ≤ p) (Rd : RunsFrom (c.env E) s1 ids S p) (Ca : Catching c S p) (on : c.on = false)
    (Sd : Said (c.env E) s1 l s) (he : p + 1 + l.length < N) (dlg : Dialog txt E s0 c0 w (.machine s c)) (len : w.length + 2 = p + 1 + l.length) (same : ∀ i, i + 3 ≤ p + 1 + l.length → w[i]? = some (ids (i + 3))) {q : ℕ}
    (pr : Prints (c.env E) s q) : Reached txt E s0 c0 N ids x S (p + 1 + l.length + 1) (w ++ [idOf ⟨M.fBYTE, q⟩]) (.char s.next c q) := by
  have F := stretch_print (R.from p2) Rd.loaded Rd.begins Rd.anchor Rd.count Sd pr (p := 4 + l.length) (by omega) (by omega) (by rw [List.length_append, List.length_singleton]; omega)
  have tk : ids (p + 1 + l.length + 1) = idOf ⟨M.fBYTE, q⟩ := by
    have := F.2 l.length ⟨M.fBYTE, q⟩ (by rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl) le_rfl
    rwa [show 4 + l.length + (p - 2) = p + 1 + l.length + 1 by omega] at this
  have dlg' := dlg.print pr
  have len' : (w ++ [idOf ⟨M.fBYTE, q⟩]).length + 2 = p + 1 + l.length + 1 := by rw [List.length_append, List.length_singleton]; omega
  have same' := same_snoc len same tk
  have hop' : M.opOf ((c.env E).rom s.next.pc) ∈ runOps := code.at dlg' len' same' he
  obtain ⟨Lv, cd⟩ := stretch_shows (R.from p2) Rd.loaded Rd.begins Rd.anchor Rd.count Sd pr hop' (by omega)
  have tl : Tells (sigN x (4 + l.length + (p - 2))) ⟨20, q⟩ := cd
  have cd : Codes (x (4 + l.length + (p - 2)) 23) 20 q := (R.from p2).tells (by omega) cd
  rw [show 4 + l.length + (p - 2) = p + 1 + l.length + 1 by omega] at cd
  have at' : 4 + l.length + p - 2 = p + 1 + l.length + 1 := by omega
  have Ca' := Lv.catching Ca on
  rw [at'] at Ca'
  have pl : Standing ids x S (p + 1 + l.length + 1) := by
    have := Lv.place R p2 (by omega) hop' (Or.inl rfl) (t := ⟨M.fBYTE, q⟩) ⟨show M.fBYTE < 20 by decide, pr.lt⟩ (by rw [show 4 + l.length + (p - 2) = p + 1 + l.length + 1 by omega]; exact tk) (q := q)
      (by have := pr.lt; omega) tl
    rwa [show 4 + l.length + (p - 2) = p + 1 + l.length + 1 by omega] at this
  refine ⟨dlg', len', same', ⟨Ca', on, fun h => ?_⟩, fun _ => pl, fun _ => by
    rw [show 4 + l.length + (p - 2) = p + 1 + l.length + 1 by omega] at tl; exact tl⟩
  obtain ⟨q1, q2⟩ := (R.next (p + 1 + l.length + 1) (by omega) h).shown cd (by have := pr.lt; omega)
  refine ⟨q1, q2, ?_⟩
  have := Lv.runs_from (ids := ids) p2 (by omega) Ca on q1 (by rw [at']; exact q2)
  rwa [at'] at this

/-- … an instruction that ends the run … -/
theorem machine_stops {w : List ℕ} {s : M.State} {c : Caught} {p : ℕ} {s1 : M.State} {l : List Tok} (p2 : 2 ≤ p) (Rd : RunsFrom (c.env E) s1 ids S p) (Ca : Catching c S p) (on : c.on = false)
    (Sd : Said (c.env E) s1 l s) {r : M.Step} (hr : M.stepM (c.env E) s = some r) (hn : r.next = none) (he : p + 1 + l.length + r.toks.length ≤ N) (dlg : Dialog txt E s0 c0 w (.machine s c)) (len : w.length + 2 = p + 1 + l.length)
    (same : ∀ i, i + 3 ≤ p + 1 + l.length → w[i]? = some (ids (i + 3))) : Reached txt E s0 c0 N ids x S (p + 1 + l.length + r.toks.length) (w ++ r.toks.map idOf) (.line s.next c) := by
  have hop : M.opOf (E.rom s.pc) ∈ runOps := code.at dlg len same (by omega)
  have recs := record_tokens R p2 Rd Sd hop hr (m := p + 1 + l.length + r.toks.length) (by omega) he le_rfl
  have ln : (l ++ r.toks).length = l.length + r.toks.length := List.length_append
  have dlg' := dlg.stop hr hn
  have len' : (w ++ r.toks.map idOf).length + 2 = p + 1 + l.length + r.toks.length := by rw [List.length_append, List.length_map]; omega
  have same' := same_append len same recs le_rfl
  have hop' : M.opOf ((c.env E).rom s.next.pc) ∈ runOps := code.at dlg' len' same' he
  obtain ⟨Lv, cd⟩ := stretch_stops (R.from p2) Rd.loaded Rd.begins Rd.anchor Rd.count Sd hop hr hn hop' (by omega)
  have at' : 3 + (l ++ r.toks).length + p - 2 = p + 1 + l.length + r.toks.length := by omega
  have tl : Tells (sigN x (3 + (l ++ r.toks).length + (p - 2))) ⟨20, 10⟩ := cd
  have cd : Codes (x (3 + (l ++ r.toks).length + (p - 2)) 23) 20 10 := (R.from p2).tells (by omega) cd
  rw [show 3 + (l ++ r.toks).length + (p - 2) = p + 1 + l.length + r.toks.length by omega] at cd
  have W := Lv.waits p2 (by omega) Ca on
  rw [at'] at W
  -- the last token is the end mark
  have pos := stepM_toks_pos hr
  obtain ⟨t, ht, f, k⟩ : ∃ t, r.toks[r.toks.length - 1]? = some t ∧ t.fam = M.fHALT ∧ Known t := by
    obtain ⟨t, ht⟩ : ∃ t, r.toks[r.toks.length - 1]? = some t := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨t, ht, ends_halt hr hn ht, M.stepM_known hr t (List.mem_of_getElem? ht)⟩
  have is := recs (r.toks.length - 1) t ht (by omega)
  have pl : Standing ids x S (p + 1 + l.length + r.toks.length) := by
    have := Lv.place R p2 (by omega) hop' (Or.inr f) k (by rw [show 3 + (l ++ r.toks).length + (p - 2) = p + 1 + l.length + 1 + (r.toks.length - 1) by omega]; exact is) (q := 10) (by norm_num) tl
    rwa [show 3 + (l ++ r.toks).length + (p - 2) = p + 1 + l.length + r.toks.length by omega] at this
  exact ⟨dlg', len', same', ⟨W, on, fun h => (R.next _ (by omega) h).char cd (by norm_num)⟩, fun _ => pl, fun _ => by
    rw [show 3 + (l ++ r.toks).length + (p - 2) = p + 1 + l.length + r.toks.length by omega] at tl; exact tl⟩

/-- … and any other instruction -/
theorem machine_steps {w : List ℕ} {s s' : M.State} {c : Caught} {p : ℕ} {s1 : M.State} {l : List Tok} (p2 : 2 ≤ p) (Rd : RunsFrom (c.env E) s1 ids S p) (Ca : Catching c S p) (on : c.on = false)
    (Sd : Said (c.env E) s1 l s) {r : M.Step} (hr : M.stepM (c.env E) s = some r) (hn : r.next = some s') (he : p + 1 + l.length + r.toks.length ≤ N) (dlg : Dialog txt E s0 c0 w (.machine s c)) (len : w.length + 2 = p + 1 + l.length)
    (same : ∀ i, i + 3 ≤ p + 1 + l.length → w[i]? = some (ids (i + 3))) : Reached txt E s0 c0 N ids x S (p + 1 + l.length + r.toks.length) (w ++ r.toks.map idOf) (.machine s' c) := by
  have hop : M.opOf (E.rom s.pc) ∈ runOps := code.at dlg len same (by omega)
  have pos := stepM_toks_pos hr
  have dlg' := dlg.step hr hn
  have len' : (w ++ r.toks.map idOf).length + 2 = p + 1 + l.length + r.toks.length := by rw [List.length_append, List.length_map]; omega
  have same' := same_append len same (record_tokens R p2 Rd Sd hop hr (m := p + 1 + l.length + r.toks.length) (by omega) he le_rfl) le_rfl
  have Sd' := Sd.step hop hr hn
  have hop' : M.opOf ((c.env E).rom s'.pc) ∈ runOps := code.at dlg' len' same' he
  obtain ⟨v, lv, hv⟩ := must_on Rd.anchor Rd.count Sd' hop'
  have ln : (l ++ r.toks).length = l.length + r.toks.length := List.length_append
  have pl : Standing ids x S (p + 1 + l.length + r.toks.length) := by
    have := record_place R p2 Rd.loaded Rd.begins hv (m := 3 + (l ++ r.toks).length) (by omega) (by omega) (by omega) fun h => absurd h (by omega)
    rwa [show 3 + (l ++ r.toks).length + (p - 2) = p + 1 + l.length + r.toks.length by omega] at this
  have tl := told_at R p2 Rd.loaded Rd.begins hv (m := 3 + (l ++ r.toks).length) (by omega) (by omega) (by omega)
  rw [show 3 + (l ++ r.toks).length + (p - 2) = p + 1 + l.length + r.toks.length by omega] at tl
  exact ⟨dlg', len', same', ⟨p, s1, l ++ r.toks, p2, Rd, Ca, on, Sd', by omega⟩, fun _ => pl, fun _ => tl⟩

/-- a run begins at position `e + 1`, with the start token or behind a character that was printed: the first turn of the machine -/
theorem machine_begins {w : List ℕ} {s : M.State} {c : Caught} {e : ℕ} (he2 : 2 ≤ e) (he : e < N) (Rd : RunsFrom (c.env E) s ids S e) (Ca : Catching c S e) (on : c.on = false) (dlg : Dialog txt E s0 c0 w (.machine s c))
    (len : w.length + 2 = e + 1) (same : ∀ i, i + 3 ≤ e + 1 → w[i]? = some (ids (i + 3))) : Reached txt E s0 c0 N ids x S (e + 1) w (.machine s c) := by
  have hop : M.opOf (E.rom s.pc) ∈ runOps := code.at dlg len same (by omega)
  have hop' : M.opOf ((c.env E).rom s.pc) ∈ runOps := hop
  obtain ⟨v, lv, hv⟩ := must_on (E := c.env E) Rd.anchor Rd.count .start hop'
  have first : ids (3 + (e - 2)) = ids (e + 1) := by rw [show 3 + (e - 2) = e + 1 by omega]
  have at' : 3 + (e - 2) = e + 1 := by omega
  have lv : 0 < v.length := lv
  have tl := told_at R he2 Rd.loaded Rd.begins hv (m := 3) le_rfl (by omega) (by omega)
  rw [at'] at tl
  refine ⟨dlg, len, same, ⟨e, s, [], he2, Rd, Ca, on, .start, rfl⟩, fun _ => ?_, fun _ => tl⟩
  rcases Rd.begins with go | ⟨ch, _, run, _, f2, f3⟩
  · have go : ids (3 + (e - 2)) = idOf ⟨M.fGO, 0⟩ := go
    have := record_place R he2 Rd.loaded Rd.begins hv (m := 3) le_rfl (by omega) (by omega) fun _ => by rw [← first]; exact go
    rwa [at'] at this
  · have ch : ids (3 + (e - 2)) < 248320 := ch
    rw [first] at ch
    simp only [shiftS_two] at run f2 f3
    obtain ⟨t, k, tl⟩ := tl
    have off : (c.add txt (ids (e + 1))).on = true → (c.add txt (ids (e + 1))).count ≤ 80 := fun h => by
      obtain ⟨_, ⟨n1, _⟩, _⟩ : ids (3 + (e - 2)) < 248320 ∧ (ids (3 + (e - 2)) ≠ qOpen ∧ ids (3 + (e - 2)) ≠ qClose) ∧ True := by
        rcases Rd.begins with go | ⟨a, b, _⟩
        · have go : ids (3 + (e - 2)) = idOf ⟨M.fGO, 0⟩ := go
          rw [first] at go; rw [go] at ch; unfold idOf at ch; omega
        · exact ⟨a, b, trivial⟩
      rw [first] at n1
      have := (Caught.on_of n1 h).2; rw [on] at this; simp at this
    have Y : Steady E s c S e false := ⟨Rd.loaded, Ca, Rd.anchor, Rd.count, zeroed_reset f2 f3, true, Or.inr fun i => by rw [run i]; simp⟩
    obtain ⟨_, I, sh, fl⟩ := Y.text R he2 hop ch fun h => Or.inl (off h)
    exact ⟨sh, Or.inr ⟨t, lt_trans k.1 (by norm_num), known_pay k, tl⟩, Or.inr ⟨⟨_, s, false, I, hop⟩, fl, Or.inl ch⟩⟩

/-- **One turn of a chat**: behind every turn stands the next one; or the run that is looked at ends inside a record. -/
theorem next_turn (calls : ShortCalls ids 2 N) {e : ℕ} {w : List ℕ} {t : Turn} (he2 : 2 ≤ e) (he : e < N) (D : Reached txt E s0 c0 N ids x S e w t) :
    (∃ e' w' t', e < e' ∧ e' ≤ N ∧ Reached txt E s0 c0 N ids x S e' w' t') ∨ ∃ s c r, t = .machine s c ∧ M.stepM (c.env E) s = some r ∧ N < e + r.toks.length := by
  obtain ⟨dlg, len, same, hold, _, _⟩ := D
  have hop := code.at dlg len same (by omega)
  cases t with
  | model s c =>
    left
    obtain ⟨W, call, hq⟩ := hold
    have q := hq he
    have call' := call.add he2 (R.textAt (n := e + 1) (by omega) q)
    obtain ⟨W', n1, n2, pl, s0', s1'⟩ := W.word R he2 hop q (call.short he2 calls (by omega))
    by_cases cl : ids (e + 1) = qClose
    · refine ⟨e + 1, w ++ [qClose], .start s (c.add txt qClose), by omega, he, ⟨dlg.close, by rw [List.length_append, List.length_singleton]; omega, same_snoc len same cl, ?_, fun _ => pl, fun _ => s1' cl⟩⟩
      rw [cl] at W'
      exact ⟨W', by unfold Caught.add; rw [ite_eq_right (by decide), ite_eq_left rfl], n2 cl⟩
    · exact ⟨e + 1, w ++ [ids (e + 1)], .model s (c.add txt (ids (e + 1))), by omega, he, ⟨dlg.word q cl, by rw [List.length_append, List.length_singleton]; omega, same_snoc len same rfl, ⟨W', call', n1 cl⟩, fun _ => pl, fun _ => ⟨q, s0' cl⟩⟩⟩
  | start s c =>
    left
    obtain ⟨W, on, go⟩ := hold
    have g := go he
    exact ⟨e + 1, w ++ [idOf ⟨M.fGO, 0⟩], .machine s c, by omega, he, machine_begins R code he2 he ⟨W.loaded, Or.inl (by show ids (3 + (e - 2)) = _; rw [show 3 + (e - 2) = e + 1 by omega]; exact g), W.anchor, W.count⟩ W.caught on dlg.start
      (by rw [List.length_append, List.length_singleton]; omega) (same_snoc len same g)⟩
  | machine s c =>
    obtain ⟨p, s1, l, p2, Rd, Ca, on, Sd, rfl⟩ := hold
    cases hr : M.stepM (c.env E) s with
    | none =>
      left
      obtain ⟨q, pr⟩ := prints_of_none (E := c.env E) hop hr
      exact ⟨_, _, _, by omega, he, machine_prints R code p2 Rd Ca on Sd he dlg len same pr⟩
    | some r =>
      have pos := stepM_toks_pos hr
      by_cases far : N < p + 1 + l.length + r.toks.length
      · exact Or.inr ⟨s, c, r, rfl, hr, far⟩
      left
      cases hn : r.next with
      | some s' => exact ⟨_, _, _, by omega, by omega, machine_steps R code p2 Rd Ca on Sd hr hn (by omega) dlg len same⟩
      | none => exact ⟨_, _, _, by omega, by omega, machine_stops R code p2 Rd Ca on Sd hr hn (by omega) dlg len same⟩
  | char s c q =>
    left
    obtain ⟨Ca, on, nx⟩ := hold
    obtain ⟨q1, q2, Rd⟩ := nx he
    exact ⟨e + 1, w ++ [charTok q], .machine s c, by omega, he, machine_begins R code he2 he Rd Ca on (dlg.char q1) (by rw [List.length_append, List.length_singleton]; omega) (same_snoc len same q2)⟩
  | line s c =>
    left
    obtain ⟨W, on, nx⟩ := hold
    have q := nx he
    obtain ⟨_, lt, no⟩ := echo_charTok (p := 10) (by norm_num)
    obtain ⟨no1, no2⟩ : charTok 10 ≠ qOpen ∧ charTok 10 ≠ qClose := no
    have same' : c.add txt (ids (e + 1)) = c := by rw [q]; unfold Caught.add; rw [ite_eq_right no1, ite_eq_right no2, ite_eq_right (by rw [on]; simp)]
    obtain ⟨W', n1, _, pl, s0', _⟩ := W.word R he2 hop (by rw [q]; exact lt) (by rw [same', on]; simp)
    rw [same'] at W'
    exact ⟨e + 1, w ++ [charTok 10], .model s c, by omega, he, ⟨dlg.line, by rw [List.length_append, List.length_singleton]; omega, same_snoc len same q, ⟨W', Or.inl fun h => by rw [on] at h; simp at h, n1 (by rw [q]; exact no2)⟩, fun _ => pl, fun _ => ⟨by rw [q]; exact lt, s0' (by rw [q]; exact no2)⟩⟩⟩

/-- **The last turn before position `N`**: it ends there, or `N` stands inside the record of its instruction. -/
theorem last_turn (calls : ShortCalls ids 2 N) {e : ℕ} {w : List ℕ} {t : Turn} (he2 : 2 ≤ e) (he : e ≤ N) (D : Reached txt E s0 c0 N ids x S e w t) :
    ∃ e' w' t', e ≤ e' ∧ e' ≤ N ∧ Reached txt E s0 c0 N ids x S e' w' t' ∧ (e' = N ∨ ∃ s c r, t' = .machine s c ∧ M.stepM (c.env E) s = some r ∧ N < e' + r.toks.length) := by
  induction h : N - e using Nat.strong_induction_on generalizing e w t with
  | _ k ih =>
    by_cases hN : e = N
    · exact ⟨e, w, t, le_rfl, he, D, Or.inl hN⟩
    rcases next_turn R code calls he2 (by omega) D with ⟨e', w', t', h1, h2, D'⟩ | x
    · obtain ⟨e2, w2, t2, a, b, c, d⟩ := ih (N - e') (by omega) (by omega) h2 D' rfl
      exact ⟨e2, w2, t2, by omega, b, c, d⟩
    · exact ⟨e, w, t, le_rfl, he, D, Or.inr x⟩

section
variable (W : Waits E s0 c0 S 2) (on : c0.on = true → ∀ i, S 3 0 0 2 0 i = 0) (first : ids 3 < 248320) (calls : ShortCalls ids 2 N)
include W on first calls

omit R code W first calls in
/-- at the beginning no call is open, or the row of the count is empty -/
theorem CallOpen.at_start : CallOpen ids c0 S 2 := by
  by_cases h : c0.on = true
  · exact Or.inr ⟨h, on h⟩
  · exact Or.inl fun h' => absurd h' h

/-- the last turn of a chat -/
theorem Chats.last (h2 : 2 ≤ N) : ∃ e w t, 2 ≤ e ∧ e ≤ N ∧ Reached txt E s0 c0 N ids x S e w t ∧ (e = N ∨ ∃ s c r, t = .machine s c ∧ M.stepM (c.env E) s = some r ∧ N < e + r.toks.length) :=
  last_turn R code calls (e := 2) (w := []) (t := .model s0 c0) le_rfl h2
    ⟨.begin, rfl, fun i h => absurd h (by omega), ⟨W, CallOpen.at_start on, fun _ => first⟩, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩

/-- **Every run of the chat program, in exact arithmetic, is a chat with the machine.**  At its beginning, position 2, the machine waits in the state `s0`, with no open tool call, and the first token is one of the text.  Every instruction
that the machine executes, and the one where it waits, is a covered operation (`CodeCovered`).  No tool call that begins here has more than 80 tokens; of one that is open at the beginning the row of the count is empty.  Then the tokens up to position `N` are the first tokens of a chat `Dialog`; if this chat is longer, the
run stands inside a record, and the further tokens are those of this record, tokens of the machine. -/
theorem chats_dialog (h2 : 2 ≤ N) : ∃ w t, Dialog txt E s0 c0 w t ∧ N ≤ w.length + 2 ∧ (∀ i, i + 3 ≤ N → w[i]? = some (ids (i + 3))) ∧ ∀ i q, N < i + 3 → w[i]? = some q → 248320 ≤ q := by
  obtain ⟨e, w, t, he2, he, ⟨dlg, len, same, hold, _, _⟩, h⟩ := R.last code W on first calls h2
  rcases h with rfl | ⟨s, c, r, rfl, hr, far⟩
  · exact ⟨w, t, dlg, by omega, same, fun i q h1 h2 => by rw [List.getElem?_eq_none (by omega)] at h2; simp at h2⟩
  · have hop := code.at dlg len same he
    obtain ⟨p, s1, l, p2, Rd, Ca, on, Sd, rfl⟩ := hold
    have recs := record_tokens R p2 Rd Sd hop hr (m := N) he le_rfl (by omega)
    have len' : (w ++ r.toks.map idOf).length + 2 = p + 1 + l.length + r.toks.length := by rw [List.length_append, List.length_map]; omega
    have behind : ∀ i q, N < i + 3 → (w ++ r.toks.map idOf)[i]? = some q → 248320 ≤ q := by
      intro i q h1 h2
      rw [List.getElem?_append_right (by omega), List.getElem?_map] at h2
      cases h3 : r.toks[i - w.length]? with
      | none => rw [h3] at h2; simp at h2
      | some t => rw [h3] at h2; simp only [Option.map_some, Option.some.injEq] at h2; rw [← h2]; unfold idOf; omega
    cases hn : r.next with
    | some s' => exact ⟨_, _, dlg.step hr hn, by omega, same_append len same recs (by omega), behind⟩
    | none => exact ⟨_, _, dlg.stop hr hn, by omega, same_append len same recs (by omega), behind⟩

/-- **What stands at every position of a chat** (see `Standing`). -/
theorem Chats.standing (h3 : 3 ≤ N) : Standing ids x S N := by
  obtain ⟨e, w, t, he2, he, ⟨dlg, len, same, hold, place, _⟩, h⟩ := R.last code W on first calls (by omega)
  rcases h with rfl | ⟨s, c, r, rfl, hr, far⟩
  · exact place h3
  by_cases eN : e = N
  · subst eN; exact place h3
  have hop := code.at dlg len same he
  obtain ⟨p, s1, l, p2, Rd, Ca, on, Sd, rfl⟩ := hold
  have := record_place R p2 Rd.loaded Rd.begins (mustSay_next Rd.anchor Rd.count Sd hop hr) (m := N - (p - 2)) (by omega) (by omega) (by rw [List.length_append]; omega) fun h => absurd h (by omega)
  rwa [show N - (p - 2) + (p - 2) = N by omega] at this

/-- **The first three tokens of a chat** are tokens of the text, but for the third, which may be the start token: if the first one does not close a tool call, a run can begin at the third at the earliest. -/
theorem Chats.first_three (h3 : 3 ≤ N) (h5 : N < 6) (q3 : ids 3 ≠ qClose) : ids N < 248320 ∨ ids N = idOf ⟨M.fGO, 0⟩ := by
  by_cases e3 : N = 3
  · subst e3; exact Or.inl first
  have hop : M.opOf (E.rom s0.pc) ∈ runOps := code.at (e := 2) .begin rfl (fun i h => absurd h (by omega)) (by omega)
  have c2 : CallOpen ids c0 S 2 := CallOpen.at_start on
  have c3 := c2.add le_rfl (R.textAt (n := 3) (by norm_num) first)
  obtain ⟨W3, n1, _⟩ := W.word R le_rfl hop first (c2.short le_rfl calls h3)
  have t4 := n1 q3 (by omega)
  by_cases e4 : N = 4
  · subst e4; exact Or.inl t4
  obtain ⟨_, m1, m2, _⟩ := W3.word R (by norm_num) hop t4 (c3.short (by norm_num) calls (by omega))
  obtain rfl : N = 5 := by omega
  by_cases q4 : ids 4 = qClose
  · exact Or.inr (m2 q4 (by norm_num))
  · exact Or.inl (m1 q4 (by norm_num))

/-- **The chat goes on**: at the last position `N` too, the code columns name a token that exists, or they are empty at a token of the text.  The one condition: a character that the program prints has a token. -/
theorem Chats.goes_on (h3 : 3 ≤ N) (chars : ∀ w s c q, Dialog txt E s0 c0 w (.char s c q) → w.length + 2 ≤ N → (∀ i, i < w.length → w[i]? = some (ids (i + 3))) → q < 260) : ∃ j, ChatNext (x N 23) (ids N) j := by
  have named : ∀ {t : Tok}, t.fam < 32 → t.pay < 65536 → Tells (sigN x N) t → ∀ j, codeTok t.fam t.pay = some j → ChatNext (x N 23) (ids N) j := fun h1 h2 tl j hj => by
    unfold ChatNext; rw [(R.tells h3 tl).read h1 h2]; exact hj
  have known : (∃ t, Known t ∧ Tells (sigN x N) t) → ∃ j, ChatNext (x N 23) (ids N) j := fun ⟨t, k, tl⟩ => ⟨_, named (lt_trans k.1 (by norm_num)) (known_pay k) tl _ (codeTok_known k)⟩
  have char : ∀ q, q < 260 → Tells (sigN x N) ⟨20, q⟩ → ∃ j, ChatNext (x N 23) (ids N) j := fun q hq tl => ⟨charTok q, named (by norm_num) (show q < 65536 by omega) tl _ (by
    show codeTok 20 q = _
    unfold codeTok; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_left hq])⟩
  obtain ⟨e, w, t, he2, he, ⟨dlg, len, same, hold, _, spoken⟩, h⟩ := R.last code W on first calls (by omega)
  have inside : ∀ s c r, t = .machine s c → M.stepM (c.env E) s = some r → e < N → N < e + r.toks.length → ∃ j, ChatNext (x N 23) (ids N) j := by
    rintro s c r rfl hr lt far
    have hop := code.at dlg len same he
    obtain ⟨p, s1, l, p2, Rd, Ca, on, Sd, rfl⟩ := hold
    have := told_at R p2 Rd.loaded Rd.begins (mustSay_next Rd.anchor Rd.count Sd hop hr) (m := N - (p - 2)) (by omega) (by omega) (by rw [List.length_append]; omega)
    rw [show N - (p - 2) + (p - 2) = N by omega] at this
    exact known this
  by_cases eN : e = N
  · subst eN
    have sy := spoken h3
    cases t with
    | model s c => exact ⟨0, by
        obtain ⟨q, z⟩ := sy
        have e : readCode (x e 23) = none := by unfold readCode; exact ite_eq_left fun i hi => by rw [net_codes R.net R.exist h3 i hi, z i hi]; norm_num
        unfold ChatNext; rw [e]; exact ⟨q, by norm_num⟩⟩
    | start s c => exact known ⟨_, by decide, sy⟩
    | machine s c => exact known sy
    | char s c q => exact char q (chars w s c q dlg (by omega) fun i hi => same i (by omega)) sy
    | line s c => exact char 10 (by norm_num) sy
  · rcases h with h | ⟨s, c, r, ht, hr, far⟩
    · exact absurd h eN
    · exact inside s c r ht hr (by omega) far

end

end

end Chip
