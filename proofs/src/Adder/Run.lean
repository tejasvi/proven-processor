/-
Adder.Run: the whole run of the program, place by place: what was printed, and a bound for the tokens that the processor will still write (by the price of each instruction, `price`).
-/
import Adder.Print

namespace Adder

open Step32 (Reg State Outcome Fault)
open Sha (get put word sto adr at' at_next adr_toNat adr_add adr_inj word_far word_same)

/-- the calls that print "error" and the end of the frame: the number of the instruction, and the character -/
def talk : List (ℕ × ℕ) := [(83, 101), (85, 114), (86, 114), (88, 111), (90, 114), (92, 10), (94, 257), (96, 10), (98, 258), (100, 10), (101, 10), (103, 259), (105, 10)]
/-- the calls that print the beginning of the frame -/
def intro : List (ℕ × ℕ) := [(4, 10), (6, 256), (8, 10)]

/-- **The bound for a whole run** on the text `T`: it grows with the number of characters that the program sees of the call -/
def budget (T : ℕ → Word) : ℕ := 3013 + 124 * (chars T).length

/-- **The places of a run on the text `T`**, with the characters that were printed and a bound for the tokens that are left -/
inductive Place (T : ℕ → Word) : List ℕ → ℕ → State → Prop
  | head {k r : ℕ} {ρ : Reg → Word} {m : Word → Byte} (hk : k < 3) (M : Mem T m) (r10 : ρ 10 = adr (intro.getD k (0, 0)).2) (r17 : ρ 17 = adr 1) (le : 2999 + 124 * (chars T).length + 4 * (2 - k) ≤ r) :
      Place T ((intro.take k).map Prod.snd) r ⟨ρ, at' (intro.getD k (0, 0)).1, m⟩
  | read {r W w g : ℕ} {acc : List ℕ} {ρ : Reg → Word} {m : Word → Byte} (h : ReadAt T (expression (chars T)) W w g acc ρ m) (le : leftR W w acc.length (seen (words T W)).length (seen (bytes w ++ words T W)).length ≤ r) :
      Place T [10, 256, 10] r ⟨ρ, at' 15, m⟩
  | add {r j : ℕ} {e : List ℕ} {a : St} {ρ : Reg → Word} {m : Word → Byte} (h : AddAt T e j a ρ m) (he : expression (chars T) = some e) (le : 26 * j + 47 * e.length + 60 ≤ r) : Place T [10, 256, 10] r ⟨ρ, at' 39, m⟩
  | carry {r n v i c : ℕ} {ρ : Reg → Word} {m : Word → Byte} (h : CarryAt T n v i c ρ m) (he : (expression (chars T)).bind total = some v) (le : 35 * (n - i) + 12 * n + 39 ≤ r) : Place T [10, 256, 10] r ⟨ρ, at' 65, m⟩
  | skip {r n v k : ℕ} {ρ : Reg → Word} {m : Word → Byte} (h : SkipAt T v n k ρ m) (he : (expression (chars T)).bind total = some v) (le : 12 * k + 39 ≤ r) : Place T [10, 256, 10] r ⟨ρ, at' 72, m⟩
  | print {r v i : ℕ} {q : List ℕ} {ρ : Reg → Word} {m : Word → Byte} (h : PrintAt T v i q ρ m) (he : (expression (chars T)).bind total = some v) (le : 12 * i + 39 ≤ r) : Place T ([10, 256, 10] ++ q) r ⟨ρ, at' 77, m⟩
  | tell {t r : ℕ} {p : List ℕ} {ρ : Reg → Word} {m : Word → Byte} (ht : t < 13) (M : Mem T m) (r10 : ρ 10 = adr (talk.getD t (0, 0)).2) (r17 : ρ 17 = adr 1) (hp : p ++ (talk.drop t).map Prod.snd = answer (chars T))
      (le : 4 * (13 - t) + 2 ≤ r) : Place T p r ⟨ρ, at' (talk.getD t (0, 0)).1, m⟩
  | halt {r : ℕ} {ρ : Reg → Word} {m : Word → Byte} (M : Mem T m) (r17 : ρ 17 = adr 93) (le : 1 ≤ r) : Place T (answer (chars T)) r ⟨ρ, at' 1, m⟩

/-- the program waits: it stands behind the call that ended the last run; of registers and data nothing is asked -/
def Waiting (σ : State) : Prop := ∃ ρ m, σ = ⟨ρ, at' 2, m⟩ ∧ Code m

theorem ecall_at {m : Word → Byte} (hc : Code m) {i : ℕ} (hi : i < 107) (h : Step32.decode (program.getD i 0) = .inst .ecall) (ρ : Reg → Word) : Step32.step ⟨ρ, at' i, m⟩ = .fault .ecall := step_at hc hi h ρ

theorem words_length (T : ℕ → Word) : ∀ n, (words T n).length = 4 * n
  | 0 => rfl
  | n + 1 => by show (bytes _ ++ words T n).length = _; rw [List.length_append, words_length T n]; show 4 + _ = _; ring
theorem seen_le (l : List ℕ) : (seen l).length ≤ l.length := List.length_filter_le _ _

/-- a run begins -/
theorem begins {T : ℕ → Word} {ρ : Reg → Word} {m : Word → Byte} (M : Mem T m) : ∃ n c σ' r', Walk n c ⟨ρ, at' 2, m⟩ σ' ∧ Place T [] r' σ' ∧ r' + c ≤ budget T :=
  ⟨2, 6, _, _, regs (xs := [.on w2, .on w3]) M.code (by decide +kernel) ⟨trivial, trivial, trivial⟩ rfl rfl rfl rfl, .head (k := 0) (by norm_num) M rfl rfl le_rfl, by unfold budget; omega⟩

/-- what follows a place -/
def Follows (T : ℕ → Word) (p : List ℕ) (r : ℕ) (σ : State) : Prop :=
  (∃ n c σ' r', Walk (n + 1) c σ σ' ∧ Place T p r' σ' ∧ r' + c ≤ r) ∨
    (Step32.step σ = .fault .ecall ∧ 1 ≤ r ∧ ((σ.x 17 = 1 ∧ (σ.x 10).toNat % 512 < 260 ∧ ∃ n c σ' r', Walk n c σ.advance σ' ∧ Place T (p ++ [(σ.x 10).toNat % 512]) r' σ' ∧ r' + c ≤ r - 1) ∨
      (σ.x 17 = 93 ∧ p = answer (chars T) ∧ Waiting σ.advance)))

section
variable {T : ℕ → Word} {r : ℕ} {ρ : Reg → Word} {m : Word → Byte}

/-- where no plain sum stands, "error" is printed -/
theorem tell_error (M : Mem T m) (h : (expression (chars T)).bind total = none) (r10 : ρ 10 = adr 101) (r17 : ρ 17 = adr 1) : Place T [10, 256, 10] 54 ⟨ρ, at' 83, m⟩ :=
  .tell (t := 0) (by norm_num) M r10 r17 (by unfold answer; rw [h]; rfl) (by norm_num)

theorem head_follows {k : ℕ} (hk : k < 3) (M : Mem T m) (r10 : ρ 10 = adr (intro.getD k (0, 0)).2) (r17 : ρ 17 = adr 1) (le : 2999 + 124 * (chars T).length + 4 * (2 - k) ≤ r) :
    Follows T ((intro.take k).map Prod.snd) r ⟨ρ, at' (intro.getD k (0, 0)).1, m⟩ := by
  have x17 : (⟨ρ, at' (intro.getD k (0, 0)).1, m⟩ : State).x 17 = 1 := r17
  have x10 : ((⟨ρ, at' (intro.getD k (0, 0)).1, m⟩ : State).x 10).toNat % 512 = (intro.getD k (0, 0)).2 := by
    show (ρ 10).toNat % 512 = _
    rw [r10]; interval_cases k <;> decide
  refine Or.inr ⟨?_, by omega, Or.inl ⟨x17, by rw [x10]; interval_cases k <;> decide, ?_⟩⟩
  · interval_cases k <;> exact ecall_at M.code (by decide) (by decide +kernel) ρ
  rw [x10, show (⟨ρ, at' (intro.getD k (0, 0)).1, m⟩ : State).advance = ⟨ρ, at' ((intro.getD k (0, 0)).1 + 1), m⟩ from by unfold State.advance; rw [at_next]]
  interval_cases k
  · show ∃ n c σ' r', Walk n c ⟨ρ, at' 5, m⟩ σ' ∧ Place T [10] r' σ' ∧ r' + c ≤ r - 1
    have path := regs (xs := [.on w5]) (ρ := ρ) (i := 5) M.code (by decide +kernel) ⟨trivial, trivial⟩ rfl rfl rfl rfl
    exact ⟨1, 3, _, _, path, .head (k := 1) (by norm_num) M rfl r17 le_rfl, by omega⟩
  · show ∃ n c σ' r', Walk n c ⟨ρ, at' 7, m⟩ σ' ∧ Place T [10, 256] r' σ' ∧ r' + c ≤ r - 1
    have path := regs (xs := [.on w7]) (ρ := ρ) (i := 7) M.code (by decide +kernel) ⟨trivial, trivial⟩ rfl rfl rfl rfl
    exact ⟨1, 3, _, _, path, .head (k := 2) (by norm_num) M rfl r17 le_rfl, by omega⟩
  · show ∃ n c σ' r', Walk n c ⟨ρ, at' 9, m⟩ σ' ∧ Place T [10, 256, 10] r' σ' ∧ r' + c ≤ r - 1
    have len : (seen (bytes 0 ++ words T 320)).length ≤ 1280 := by rw [seen_zero]; exact (seen_le _).trans (by rw [words_length])
    have path := regs (xs := [.on w9, .on w10, .on w11, .on w12, .on w13, .on w14]) (ρ := ρ) (i := 9) M.code (by decide +kernel) ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ rfl rfl rfl rfl
    refine ⟨6, 18, _, 2980 + 124 * (chars T).length, path, .read (W := 320) (w := 0) (g := 2) (acc := []) ?_ ?_, by omega⟩
    · exact { mem := M, r5 := rfl, r6 := rfl, r7 := rfl, r28 := rfl, r10 := rfl, r17 := r17, left := le_rfl, lt := by norm_num, signs := le_rfl, cells := fun i hi => by simp at hi, small := by simp
              rest := by rw [seen_zero]; exact find_expression _
              room := by simpa using len }
    · rw [seen_zero]; show leftR 320 0 0 (chars T).length (chars T).length ≤ _
      unfold leftR wid; simp only [ite_true]; omega

theorem read_follows {W w g : ℕ} {acc : List ℕ} (h : ReadAt T (expression (chars T)) W w g acc ρ m) (le : leftR W w acc.length (seen (words T W)).length (seen (bytes w ++ words T W)).length ≤ r) : Follows T [10, 256, 10] r ⟨ρ, at' 15, m⟩ := by
  left
  unfold leftR at le
  by_cases w0 : w = 0
  · by_cases W0 : W = 0
    · obtain ⟨e, ρ', s, r10, r17⟩ := h.ends w0 W0
      exact ⟨2, _, _, 54, s, tell_error h.mem (by rw [e]; rfl) r10 r17, by omega⟩
    · obtain ⟨ρ', s, h'⟩ := h.next w0 (by omega)
      have e : (seen (words T W)).length = (seen (bytes (T (324 - W)).toNat)).length + (seen (words T (W - 1))).length := by
        obtain ⟨n, rfl⟩ : ∃ n, W = n + 1 := ⟨W - 1, by omega⟩
        rw [← List.length_append, ← seen_append]; rfl
      have e2 : (seen (bytes (T (324 - W)).toNat ++ words T (W - 1))).length = (seen (bytes (T (324 - W)).toNat)).length + (seen (words T (W - 1))).length := by rw [seen_append, List.length_append]
      have := wid_seen (T (324 - W)).isLt
      rw [w0, seen_zero] at le
      exact ⟨4, _, _, _, s, .read h' le_rfl, by unfold leftR; rw [e2, ← e]; omega⟩
  · have wn := wid_next w0 h.lt
    by_cases c0 : w % 256 = 0
    · obtain ⟨ρ', s, h'⟩ := h.skip w0 c0
      have e : (seen (bytes w ++ words T W)).length = (seen (bytes (w / 256) ++ words T W)).length := by rw [seen_bytes h.lt, ite_eq_left c0]; rfl
      exact ⟨3, _, _, _, s, .read h' le_rfl, by unfold leftR; rw [← e]; omega⟩
    · by_cases g0 : g = 0
      · by_cases is : w % 256 = 60
        · -- the expression is complete
          obtain ⟨e, ρ', s, r7, r28, r29, r11, r14, r15, r17⟩ := h.found w0 g0 is
          have rm := h.room
          refine ⟨11, _, _, 26 * acc.length + 47 * acc.length + 60, s, .add (e := acc) (j := acc.length) (a := ⟨0, 0, 0⟩) ?_ e le_rfl, by omega⟩
          exact { mem := h.mem, r7 := r7, r28 := r28, r29 := r29, r11 := r11, r14 := r14, r15 := r15, r17 := r17, le := le_rfl, room := by omega, chars := fun i hi => (h.cells i hi).1, small := h.small
                  known := by rw [List.drop_length]; rfl
                  places := Nat.zero_le _, mode := by norm_num
                  bound := fun i hi => by rw [(h.cells i hi).2, adr_toNat (by norm_num)]; exact Nat.zero_le _
                  sum := by unfold cells; exact Finset.sum_eq_zero fun i hi => by show (num m i).toNat * 10 ^ i = 0; rw [(h.cells i (Finset.mem_range.mp hi)).2, adr_toNat (by norm_num), zero_mul]
                  less := by show 0 < _; positivity }
        · obtain ⟨ρ', m', n, s, h', e1, e2⟩ := h.store w0 c0 g0 is
          exact ⟨10, _, _, _, s, .read h' le_rfl, by unfold leftR; rw [← e1, List.length_append, List.length_singleton]; rw [e2] at le; omega⟩
      · by_cases is : w % 256 = 62
        · obtain ⟨ρ', n, s, h', e1, e2⟩ := h.sign w0 g0 is
          exact ⟨8, _, _, _, s, .read h' le_rfl, by unfold leftR; rw [← e1]; rw [e2] at le; omega⟩
        · obtain ⟨ρ', n, s, h', e1, e2⟩ := h.before w0 c0 g0 is
          exact ⟨6, _, _, _, s, .read h' le_rfl, by unfold leftR; rw [← e1]; rw [e2] at le; omega⟩

theorem add_follows {j : ℕ} {e : List ℕ} {a : St} (h : AddAt T e j a ρ m) (he : expression (chars T) = some e) (le : 26 * j + 47 * e.length + 60 ≤ r) : Follows T [10, 256, 10] r ⟨ρ, at' 39, m⟩ := by
  left
  have bad : total e = none → (expression (chars T)).bind total = none := fun h => by rw [he]; exact h
  cases j with
  | zero =>
    by_cases s0 : a.s = 0
    · obtain ⟨e, ρ', s, r10, r17⟩ := h.empty s0
      exact ⟨2, _, _, 54, s, tell_error h.mem (bad e) r10 r17, by omega⟩
    · obtain ⟨t, pos, ρ', s, r7, r28, r11, r14, r17⟩ := h.full s0
      have rm := h.room
      refine ⟨2, _, _, 35 * (e.length - 0) + 12 * e.length + 39, s, .carry (n := e.length) (v := a.v) (i := 0) (c := 0) ?_ (by rw [he]; exact t) le_rfl, by omega⟩
      exact { mem := h.mem, r7 := r7, r28 := r28, r11 := r11, r14 := r14, r17 := r17, lt := pos, room := rm, low := fun l hl => absurd hl (by omega), bound := fun l hl => (h.bound l hl).trans (by omega), carry := by norm_num
              sum := by rw [zero_mul, add_zero]; exact h.sum
              less := h.less }
  | succ j =>
    by_cases n1 : 48 ≤ e.getD j 0 ∧ e.getD j 0 < 58
    · by_cases s2 : a.s = 2
      · obtain ⟨e, ρ', s, r10, r17⟩ := h.twice n1 s2
        exact ⟨6, _, _, 54, s, tell_error h.mem (bad e) r10 r17, by omega⟩
      · obtain ⟨ρ', m', a', s, h'⟩ := h.digit n1 s2
        exact ⟨11, _, _, _, s, .add h' he le_rfl, by omega⟩
    · by_cases n2 : e.getD j 0 = 43
      · by_cases s0 : a.s = 0
        · obtain ⟨e, ρ', s, r10, r17⟩ := h.lone n2 s0
          exact ⟨8, _, _, 54, s, tell_error h.mem (bad e) r10 r17, by omega⟩
        · obtain ⟨ρ', a', s, h'⟩ := h.plus n2 s0
          exact ⟨10, _, _, _, s, .add h' he le_rfl, by omega⟩
      · by_cases n3 : Blank (e.getD j 0)
        · obtain ⟨n, ρ', a', hn, s, h'⟩ := h.blank n3
          exact ⟨n, _, _, _, s, .add h' he le_rfl, by omega⟩
        · obtain ⟨e, ρ', s, r10, r17⟩ := h.odd n1 n2 (fun c => n3 (Or.inl c)) fun c => n3 (Or.inr c)
          exact ⟨10, _, _, 54, s, tell_error h.mem (bad e) r10 r17, by omega⟩

theorem print_follows {v i : ℕ} {q : List ℕ} (h : PrintAt T v i q ρ m) (he : (expression (chars T)).bind total = some v) (le : 12 * i + 39 ≤ r) : Follows T ([10, 256, 10] ++ q) r ⟨ρ, at' 77, m⟩ := by
  have d := h.digits i le_rfl
  have x10 : ((⟨ρ, at' 77, m⟩ : State).x 10).toNat % 512 = 48 + (num m i).toNat := by
    show (ρ 10).toNat % 512 = _
    rw [h.r10, adr_toNat (by omega)]; omega
  refine Or.inr ⟨ecall_at h.mem.code (by decide) (by decide +kernel) ρ, by omega, Or.inl ⟨h.r17, by rw [x10]; omega, ?_⟩⟩
  rw [x10, show (⟨ρ, at' 77, m⟩ : State).advance = ⟨ρ, at' 78, m⟩ from by unfold State.advance; rw [at_next]]
  cases i with
  | zero =>
    obtain ⟨e, ρ', s, r10, r17⟩ := h.ends
    refine ⟨2, _, _, 34, s, .tell (t := 5) (by norm_num) h.mem r10 r17 ?_ (by norm_num), by omega⟩
    unfold answer; rw [he, List.append_assoc [10, 256, 10] q, ← e]; rfl
  | succ i =>
    obtain ⟨ρ', s, h'⟩ := h.goes
    exact ⟨5, _, _, _, s, by rw [List.append_assoc]; exact .print h' he le_rfl, by omega⟩

theorem tell_follows {t : ℕ} {p : List ℕ} (ht : t < 13) (M : Mem T m) (r10 : ρ 10 = adr (talk.getD t (0, 0)).2) (r17 : ρ 17 = adr 1) (hp : p ++ (talk.drop t).map Prod.snd = answer (chars T)) (le : 4 * (13 - t) + 2 ≤ r) :
    Follows T p r ⟨ρ, at' (talk.getD t (0, 0)).1, m⟩ := by
  have x17 : (⟨ρ, at' (talk.getD t (0, 0)).1, m⟩ : State).x 17 = 1 := r17
  have x10 : ((⟨ρ, at' (talk.getD t (0, 0)).1, m⟩ : State).x 10).toNat % 512 = (talk.getD t (0, 0)).2 := by
    show (ρ 10).toNat % 512 = _
    rw [r10]; interval_cases t <;> decide
  refine Or.inr ⟨?_, by omega, Or.inl ⟨x17, by rw [x10]; interval_cases t <;> decide, ?_⟩⟩
  · interval_cases t <;> exact ecall_at M.code (by decide) (by decide +kernel) ρ
  rw [x10, show (⟨ρ, at' (talk.getD t (0, 0)).1, m⟩ : State).advance = ⟨ρ, at' ((talk.getD t (0, 0)).1 + 1), m⟩ from by unfold State.advance; rw [at_next]]
  by_cases last : t = 12
  · subst last
    refine ⟨2, 4, _, 1, regs (xs := [.jp w106 0, .on w0]) M.code (by decide +kernel) ⟨rfl, trivial, trivial⟩ rfl rfl rfl rfl, ?_, by omega⟩
    rw [show p ++ [(talk.getD 12 (0, 0)).2] = answer (chars T) from hp]
    exact .halt M rfl le_rfl
  · have hp' : p ++ [(talk.getD t (0, 0)).2] ++ (talk.drop (t + 1)).map Prod.snd = answer (chars T) := by
      rw [← hp, List.append_assoc]; congr 1; interval_cases t <;> rfl
    have same : t = 1 ∨ t = 9 → (talk.getD t (0, 0)).1 + 1 = (talk.getD (t + 1) (0, 0)).1 ∧ (talk.getD t (0, 0)).2 = (talk.getD (t + 1) (0, 0)).2 := by rintro (rfl | rfl) <;> decide
    by_cases s : t = 1 ∨ t = 9
    · obtain ⟨a, b⟩ := same s
      rw [a]
      exact ⟨0, 0, _, 4 * (13 - (t + 1)) + 2, ⟨rfl, le_rfl⟩, .tell (by omega) M (by rw [r10, b]) r17 hp' le_rfl, by omega⟩
    · have one : ∃ ρ', Walk 1 3 ⟨ρ, at' ((talk.getD t (0, 0)).1 + 1), m⟩ ⟨ρ', at' (talk.getD (t + 1) (0, 0)).1, m⟩ ∧ ρ' 10 = adr (talk.getD (t + 1) (0, 0)).2 ∧ ρ' 17 = adr 1 := by
        have go : ∀ (i : ℕ) (x : Move) (c : ℕ) (imm : BitVec 12), x = .on (.opImm .add 10 0 imm) → follows i [x] = true → imm.signExtend 32 = adr c →
            ∃ ρ', Walk 1 3 ⟨ρ, at' i, m⟩ ⟨ρ', at' (i + 1), m⟩ ∧ ρ' 10 = adr c ∧ ρ' 17 = adr 1 := fun i x c imm hx hf hc => by
          subst hx
          refine ⟨_, regs (xs := [.on (.opImm .add 10 0 imm)]) M.code hf ⟨trivial, trivial⟩ rfl rfl rfl rfl, ?_, r17⟩
          show adr 0 + imm.signExtend 32 = _
          rw [hc, adr_add, Nat.zero_add]
        interval_cases t
        · exact go 84 (.on w84) 114 _ rfl (by decide +kernel) (by decide)
        · exact absurd (Or.inl rfl) s
        · exact go 87 (.on w87) 111 _ rfl (by decide +kernel) (by decide)
        · exact go 89 (.on w89) 114 _ rfl (by decide +kernel) (by decide)
        · exact go 91 (.on w91) 10 _ rfl (by decide +kernel) (by decide)
        · exact go 93 (.on w93) 257 _ rfl (by decide +kernel) (by decide)
        · exact go 95 (.on w95) 10 _ rfl (by decide +kernel) (by decide)
        · exact go 97 (.on w97) 258 _ rfl (by decide +kernel) (by decide)
        · exact go 99 (.on w99) 10 _ rfl (by decide +kernel) (by decide)
        · exact absurd (Or.inr rfl) s
        · exact go 102 (.on w102) 259 _ rfl (by decide +kernel) (by decide)
        · exact go 104 (.on w104) 10 _ rfl (by decide +kernel) (by decide)
        · exact absurd rfl last
      obtain ⟨ρ', a, b, c⟩ := one
      exact ⟨1, 3, _, 4 * (13 - (t + 1)) + 2, a, .tell (by omega) M b c hp' le_rfl, by omega⟩

/-- **From every place the program goes on as it should.** -/
theorem Place.follows {p : List ℕ} {σ : State} (h : Place T p r σ) : Follows T p r σ := by
  cases h with
  | head hk M r10 r17 le => exact head_follows hk M r10 r17 le
  | read h le => exact read_follows h le
  | add h he le => exact add_follows h he le
  | carry h he le =>
    have hl := h.lt
    obtain ⟨ρ', m', ⟨_, c', s, h'⟩ | ⟨e, s, h'⟩⟩ := h.goes
    · exact Or.inl ⟨6, _, _, _, s, .carry h' he le_rfl, by omega⟩
    · exact Or.inl ⟨6, _, _, _, s, .skip h' he le_rfl, by omega⟩
  | skip h he le =>
    have hp := h.pos
    obtain ⟨ρ', ⟨_, s, h'⟩ | ⟨n, hn, s, h'⟩⟩ := h.goes
    · exact Or.inl ⟨3, _, _, _, s, .skip h' he le_rfl, by omega⟩
    · exact Or.inl ⟨n, _, _, _, s, .print (q := []) h' he le_rfl, by omega⟩
  | print h he le => exact print_follows h he le
  | tell ht M r10 r17 hp le => exact tell_follows ht M r10 r17 hp le
  | @halt r ρ m M r17 le =>
    refine Or.inr ⟨ecall_at M.code (by decide) (by decide +kernel) _, le, Or.inr ⟨?_, rfl, ρ, m, ?_, M.code⟩⟩
    · exact r17
    · unfold State.advance; rw [at_next]

end

end Adder
