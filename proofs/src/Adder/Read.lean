/-
Adder.Read: the first loop of the program.  It reads the text of the call character by character, finds the expression and writes its characters into the cells.
-/
import Adder.Words
import Adder.Decoded

namespace Adder

open Step32 (Reg State)
open Sha (get put word sto adr at' at_next adr_toNat adr_add adr_inj word_far word_same)

theorem seen_bytes {w : ℕ} (hw : w < 2 ^ 32) (l : List ℕ) : seen (bytes w ++ l) = (if w % 256 = 0 then [] else [w % 256]) ++ seen (bytes (w / 256) ++ l) := by
  have e : bytes (w / 256) = [w / 256 % 256, w / 65536 % 256, w / 16777216 % 256, 0] := by
    unfold bytes; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    rw [show w / (256 * 16777216) % 256 = 0 by omega]
  rw [e]; unfold bytes seen
  by_cases h : w % 256 = 0
  · rw [ite_eq_left h]; simp [List.filter_cons, h]
  · rw [ite_eq_right h]; simp [List.filter_cons, h]
theorem seen_zero (l : List ℕ) : seen (bytes 0 ++ l) = seen l := by unfold seen bytes; simp

/-- the number of bytes of a word that are still to be read -/
def wid (w : ℕ) : ℕ := if w = 0 then 0 else if w < 256 then 1 else if w < 65536 then 2 else if w < 16777216 then 3 else 4
theorem wid_next {w : ℕ} (h : w ≠ 0) (hw : w < 2 ^ 32) : wid w = wid (w / 256) + 1 := by unfold wid; split_ifs <;> omega
theorem wid_le (w : ℕ) : wid w ≤ 4 := by unfold wid; split_ifs <;> omega

/-- The program stands at the beginning of the loop: `W` words of the buffer are left, `w` is left of the word that is being read, `g` signs '>' have to come, and the cells hold the characters `acc`.  The expression of the call is `E`. -/
structure ReadAt (T : ℕ → Word) (E : Option (List ℕ)) (W w g : ℕ) (acc : List ℕ) (ρ : Reg → Word) (m : Word → Byte) : Prop where
  mem : Mem T m
  r5 : ρ 5 = adr (0x8510 - 4 * W)
  r6 : ρ 6 = adr 0x8510
  r7 : ρ 7 = adr (8 * acc.length)
  r28 : ρ 28 = adr g
  r10 : ρ 10 = adr w
  r17 : ρ 17 = adr 1
  left : W ≤ 320
  lt : w < 2 ^ 32
  signs : g ≤ 2
  cells : ∀ i, i < acc.length → chr m i = adr (acc.getD i 0) ∧ num m i = adr 0
  small : ∀ c ∈ acc, c < 256
  rest : find g acc (seen (bytes w ++ words T W)) = E
  room : acc.length + (seen (bytes w ++ words T W)).length ≤ 1280

theorem seen_append (a b : List ℕ) : seen (a ++ b) = seen a ++ seen b := List.filter_append _ _
/-- a word that is not zero holds a character -/
theorem wid_seen {w : ℕ} (hw : w < 2 ^ 32) : wid w ≤ 4 * (seen (bytes w)).length := by
  by_cases h : w = 0
  · subst h; exact Nat.zero_le _
  · have a := wid_le w
    have b : (seen (bytes w)).length ≠ 0 := fun e => by
      have z : ∀ c ∈ bytes w, c = 0 := fun c hc => by
        by_contra ne
        have : c ∈ seen (bytes w) := List.mem_filter.mpr ⟨hc, by simpa using ne⟩
        rw [List.eq_nil_of_length_eq_zero e] at this; simp at this
      have z0 := z (w % 256) (by simp [bytes])
      have z1 := z (w / 256 % 256) (by simp [bytes])
      have z2 := z (w / 65536 % 256) (by simp [bytes])
      have z3 := z (w / 16777216 % 256) (by simp [bytes])
      omega
    omega

/-- a bound for the tokens that are left: `W` words of the buffer are to come, `w` is left of the present one, `a` characters stand in the cells, `b` characters are in the words to come, and `r` with those of the present word -/
def leftR (W w a b r : ℕ) : ℕ := 9 * W + 8 * wid w + 32 * b + 19 * r + 73 * (a + r) + 100

/-- the registers behind a path, and its price -/
theorem regs {xs : List Move} {ρ : Reg → Word} {m : Word → Byte} {i n j c : ℕ} {ρ' : Reg → Word} {m' : Word → Byte} (hc : Code m) (hf : follows i xs = true) (hk : oks xs (ρ, m)) (hn : xs.length = n) (hp : cost xs = c) (hj : ends i xs = j)
    (he : effs xs (ρ, m) = (ρ', m')) : Walk n c ⟨ρ, at' i, m⟩ ⟨ρ', at' j, m'⟩ := by
  have := (run_path xs i ρ m hc hf hk).1
  rw [hn, hp, hj, he] at this; exact this

section
variable {T : ℕ → Word} {E : Option (List ℕ)} {W w g : ℕ} {acc : List ℕ} {ρ : Reg → Word} {m : Word → Byte} (h : ReadAt T E W w g acc ρ m)
include h

/-- the buffer was read to its end, and no '<' came: there is no expression -/
theorem ReadAt.ends (w0 : w = 0) (W0 : W = 0) : E = none ∧ ∃ ρ', Walk 3 5 ⟨ρ, at' 15, m⟩ ⟨ρ', at' 83, m⟩ ∧ ρ' 10 = adr 101 ∧ ρ' 17 = adr 1 := by
  subst w0; subst W0
  refine ⟨?_, _, regs (xs := [.on w15, .jp w16 82, .on w82]) h.mem.code (by decide +kernel) ⟨?_, ?_, trivial, trivial⟩ rfl rfl rfl rfl, rfl, h.r17⟩
  · rw [← h.rest, seen_zero]; cases g <;> rfl
  · show Step32.cond .ne (ρ 10) 0 = false
    rw [h.r10]; rfl
  · show Step32.cond .eq (ρ 5) (ρ 6) = true
    rw [h.r5, h.r6]; decide

/-- the word is read, and the next one comes -/
theorem ReadAt.next (w0 : w = 0) (W0 : 0 < W) : ∃ ρ', Walk 5 9 ⟨ρ, at' 15, m⟩ ⟨ρ', at' 15, m⟩ ∧ ReadAt T E (W - 1) (T (324 - W)).toNat g acc ρ' m := by
  subst w0
  have hW := h.left
  have a5 : ρ 5 + (0#12).signExtend 32 = adr (0x8000 + 4 * (324 - W)) := by rw [h.r5, adr_sx (k := 0) (by decide)]; congr 1; omega
  refine ⟨_, regs (xs := [.on w15, .on w16, .on w17, .on w18, .jp w19 15]) h.mem.code (by decide +kernel) ⟨?_, ?_, ?_, trivial, rfl, trivial⟩ rfl rfl rfl rfl, ?_⟩
  · show Step32.cond .ne (ρ 10) 0 = false
    rw [h.r10]; rfl
  · show Step32.cond .eq (ρ 5) (ρ 6) = false
    rw [h.r5, h.r6, cond_eq (by omega) (by omega)]; exact decide_eq_false (by omega)
  · show (ρ 5 + (0#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 5 + (0#12).signExtend 32).toNat < 0x8800
    rw [a5, adr_toNat (by omega)]; omega
  · have v : word m (ρ 5 + (0#12).signExtend 32) = T (324 - W) := by rw [a5]; exact h.mem.text _ (by omega)
    have e : words T W = bytes (T (324 - W)).toNat ++ words T (W - 1) := by
      obtain ⟨n, rfl⟩ : ∃ n, W = n + 1 := ⟨W - 1, by omega⟩
      rfl
    have r := h.rest
    have q := h.room
    rw [seen_zero, e] at r q
    exact { mem := h.mem
            r5 := by show ρ 5 + (4#12).signExtend 32 = _; rw [h.r5, adr_sx (k := 4) (by decide)]; congr 1; omega
            r6 := h.r6, r7 := h.r7, r28 := h.r28
            r10 := by show word m (ρ 5 + (0#12).signExtend 32) = _; rw [v]; exact (adr_self _).symm
            r17 := h.r17, left := by omega, lt := (T _).isLt, signs := h.signs, cells := h.cells, small := h.small, rest := r, room := q }

omit h in
theorem ne_zero (h0 : w ≠ 0) (hw : w < 2 ^ 32) : Step32.cond .ne (adr w) 0 = true := by rw [show (0 : Word) = adr 0 from rfl, cond_ne hw (by norm_num)]; exact decide_eq_true h0

/-- a zero inside of a word is skipped -/
theorem ReadAt.skip (w0 : w ≠ 0) (c0 : w % 256 = 0) : ∃ ρ', Walk 4 8 ⟨ρ, at' 15, m⟩ ⟨ρ', at' 15, m⟩ ∧ ReadAt T E W (w / 256) g acc ρ' m := by
  have hw := h.lt
  have r := h.rest
  have q := h.room
  rw [seen_bytes hw, ite_eq_left c0, List.nil_append] at r q
  refine ⟨_, regs (xs := [.jp w15 20, .on w20, .on w21, .jp w22 15]) h.mem.code (by decide +kernel) ⟨?_, trivial, trivial, ?_, trivial⟩ rfl rfl rfl rfl, ?_⟩
  · show Step32.cond .ne (ρ 10) 0 = true
    rw [h.r10]; exact ne_zero w0 hw
  · show Step32.cond .eq (Step32.alu .and (ρ 10) ((255#12).signExtend 32)) 0 = true
    rw [h.r10, alu_and hw, c0]; rfl
  · exact { mem := h.mem, r5 := h.r5, r6 := h.r6, r7 := h.r7, r28 := h.r28
            r10 := by show Step32.alu .srl (ρ 10) ((8#5).setWidth 32) = _; rw [h.r10, alu_srl hw]
            r17 := h.r17, left := h.left, lt := by omega, signs := h.signs, cells := h.cells, small := h.small, rest := r, room := q }

/-- a character before the second '>' is skipped -/
theorem ReadAt.before (w0 : w ≠ 0) (c0 : w % 256 ≠ 0) (g0 : g ≠ 0) (ne : w % 256 ≠ 62) :
    ∃ ρ' r, Walk 7 13 ⟨ρ, at' 15, m⟩ ⟨ρ', at' 15, m⟩ ∧ ReadAt T E W (w / 256) g acc ρ' m ∧ r = (seen (bytes (w / 256) ++ words T W)).length ∧ (seen (bytes w ++ words T W)).length = r + 1 := by
  have hw := h.lt
  have sg := h.signs
  have r := h.rest
  have q := h.room
  have len : (seen (bytes w ++ words T W)).length = (seen (bytes (w / 256) ++ words T W)).length + 1 := by rw [seen_bytes hw, ite_eq_right c0]; simp
  rw [seen_bytes hw, ite_eq_right c0] at r
  refine ⟨_, _, regs (xs := [.jp w15 20, .on w20, .on w21, .on w22, .on w23, .on w24, .jp w25 15]) h.mem.code (by decide +kernel) ⟨?_, trivial, trivial, ?_, ?_, trivial, ?_, trivial⟩ rfl rfl rfl rfl, ?_, rfl, len⟩
  · show Step32.cond .ne (ρ 10) 0 = true
    rw [h.r10]; exact ne_zero w0 hw
  · show Step32.cond .eq (Step32.alu .and (ρ 10) ((255#12).signExtend 32)) (adr 0) = false
    rw [h.r10, alu_and hw, cond_eq (by omega) (by norm_num)]; exact decide_eq_false c0
  · show Step32.cond .eq (ρ 28) (adr 0) = false
    rw [h.r28, cond_eq (by omega) (by norm_num)]; exact decide_eq_false g0
  · show Step32.cond .ne (Step32.alu .and (ρ 10) ((255#12).signExtend 32) + (0xfc2#12).signExtend 32) (adr 0) = true
    rw [h.r10, alu_and hw, adr_less (k := 62) (by decide), cond_ne (less_lt _ _) (by norm_num)]
    exact decide_eq_true fun e => ne ((less_zero (by omega) (by norm_num) (by norm_num)).mp e)
  · refine { mem := h.mem, r5 := h.r5, r6 := h.r6, r7 := h.r7, r28 := h.r28, r10 := ?_, r17 := h.r17, left := h.left, lt := by omega, signs := h.signs, cells := h.cells, small := h.small, rest := ?_, room := by omega }
    · show Step32.alu .srl (ρ 10) ((8#5).setWidth 32) = _; rw [h.r10, alu_srl hw]
    · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
      rw [← r]; show _ = if w % 256 = 62 then _ else _
      rw [ite_eq_right ne]; rfl

/-- a '>' is counted -/
theorem ReadAt.sign (w0 : w ≠ 0) (g0 : g ≠ 0) (is : w % 256 = 62) :
    ∃ ρ' r, Walk 9 17 ⟨ρ, at' 15, m⟩ ⟨ρ', at' 15, m⟩ ∧ ReadAt T E W (w / 256) (g - 1) acc ρ' m ∧ r = (seen (bytes (w / 256) ++ words T W)).length ∧ (seen (bytes w ++ words T W)).length = r + 1 := by
  have hw := h.lt
  have sg := h.signs
  have r := h.rest
  have q := h.room
  have c0 : w % 256 ≠ 0 := by omega
  have len : (seen (bytes w ++ words T W)).length = (seen (bytes (w / 256) ++ words T W)).length + 1 := by rw [seen_bytes hw, ite_eq_right c0]; simp
  rw [seen_bytes hw, ite_eq_right c0] at r
  refine ⟨_, _, regs (xs := [.jp w15 20, .on w20, .on w21, .on w22, .on w23, .on w24, .on w25, .on w26, .jp w27 15]) h.mem.code (by decide +kernel) ⟨?_, trivial, trivial, ?_, ?_, trivial, ?_, trivial, rfl, trivial⟩ rfl rfl rfl rfl, ?_, rfl, len⟩
  · show Step32.cond .ne (ρ 10) 0 = true
    rw [h.r10]; exact ne_zero w0 hw
  · show Step32.cond .eq (Step32.alu .and (ρ 10) ((255#12).signExtend 32)) (adr 0) = false
    rw [h.r10, alu_and hw, cond_eq (by omega) (by norm_num)]; exact decide_eq_false c0
  · show Step32.cond .eq (ρ 28) (adr 0) = false
    rw [h.r28, cond_eq (by omega) (by norm_num)]; exact decide_eq_false g0
  · show Step32.cond .ne (Step32.alu .and (ρ 10) ((255#12).signExtend 32) + (0xfc2#12).signExtend 32) (adr 0) = false
    rw [h.r10, alu_and hw, adr_less (k := 62) (by decide), is]; decide
  · refine { mem := h.mem, r5 := h.r5, r6 := h.r6, r7 := h.r7, r28 := ?_, r10 := ?_, r17 := h.r17, left := h.left, lt := by omega, signs := by omega, cells := h.cells, small := h.small, rest := ?_, room := by omega }
    · show ρ 28 + (0xfff#12).signExtend 32 = _
      rw [h.r28, adr_less (k := 1) (by decide), less_eq (by omega) (by omega) (by norm_num)]
    · show Step32.alu .srl (ρ 10) ((8#5).setWidth 32) = _; rw [h.r10, alu_srl hw]
    · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
      rw [← r]; show _ = if w % 256 = 62 then _ else _
      rw [ite_eq_left is]; rfl

/-- a character of the expression goes into the next cell -/
theorem ReadAt.store (w0 : w ≠ 0) (c0 : w % 256 ≠ 0) (g0 : g = 0) (ne : w % 256 ≠ 60) :
    ∃ ρ' m' r, Walk 11 19 ⟨ρ, at' 15, m⟩ ⟨ρ', at' 15, m'⟩ ∧ ReadAt T E W (w / 256) 0 (acc ++ [w % 256]) ρ' m' ∧ r = (seen (bytes (w / 256) ++ words T W)).length ∧ (seen (bytes w ++ words T W)).length = r + 1 := by
  subst g0
  have hw := h.lt
  have r := h.rest
  have q := h.room
  have len : (seen (bytes w ++ words T W)).length = (seen (bytes (w / 256) ++ words T W)).length + 1 := by rw [seen_bytes hw, ite_eq_right c0]; simp
  rw [seen_bytes hw, ite_eq_right c0] at r
  have a0 : ρ 7 + (0#12).signExtend 32 = adr (8 * acc.length) := by rw [h.r7, adr_sx (k := 0) (by decide)]; rfl
  have a4 : ρ 7 + (4#12).signExtend 32 = adr (8 * acc.length + 4) := by rw [h.r7, adr_sx (k := 4) (by decide)]
  refine ⟨_, _, _, regs (xs := [.jp w15 20, .on w20, .on w21, .on w22, .jp w23 28, .on w28, .on w29, .on w30, .on w31, .on w32, .jp w33 15]) h.mem.code (by decide +kernel)
    ⟨?_, trivial, trivial, ?_, ?_, trivial, ?_, ?_, ?_, trivial, rfl, trivial⟩ rfl rfl rfl rfl, ?_, rfl, len⟩
  · show Step32.cond .ne (ρ 10) 0 = true
    rw [h.r10]; exact ne_zero w0 hw
  · show Step32.cond .eq (Step32.alu .and (ρ 10) ((255#12).signExtend 32)) (adr 0) = false
    rw [h.r10, alu_and hw, cond_eq (by omega) (by norm_num)]; exact decide_eq_false c0
  · show Step32.cond .eq (ρ 28) (adr 0) = true
    rw [h.r28]; decide
  · show Step32.cond .eq (Step32.alu .and (ρ 10) ((255#12).signExtend 32) + (0xfc4#12).signExtend 32) (adr 0) = false
    rw [h.r10, alu_and hw, adr_less (k := 60) (by decide), cond_eq (less_lt _ _) (by norm_num)]
    exact decide_eq_false fun e => ne ((less_zero (by omega) (by norm_num) (by norm_num)).mp e)
  · show (ρ 7 + (0#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 7 + (0#12).signExtend 32).toNat < 0x8000
    rw [a0, adr_toNat (by omega)]; omega
  · show (ρ 7 + (4#12).signExtend 32).toNat % 4 = 0 ∧ (ρ 7 + (4#12).signExtend 32).toNat < 0x8000
    rw [a4, adr_toNat (by omega)]; omega
  · show ReadAt _ _ _ _ _ _ _ (sto (sto m (ρ 7 + (0#12).signExtend 32) (Step32.alu .and (ρ 10) ((255#12).signExtend 32))) (ρ 7 + (4#12).signExtend 32) (adr 0))
    rw [a0, a4, h.r10, alu_and hw]
    refine { mem := (h.mem.sto (by omega) (by omega) _).sto (by omega) (by omega) _, r5 := h.r5, r6 := h.r6, r7 := ?_, r28 := h.r28, r10 := ?_, r17 := h.r17, left := h.left, lt := by omega, signs := by omega, cells := fun i hi => ?_, small := fun c hc => ?_, rest := ?_, room := ?_ }
    · show ρ 7 + (8#12).signExtend 32 = _
      rw [h.r7, adr_sx (k := 8) (by decide), List.length_append, List.length_singleton]; congr 1
    · show Step32.alu .srl (ρ 10) ((8#5).setWidth 32) = _; rw [h.r10, alu_srl hw]
    · rw [List.length_append, List.length_singleton] at hi
      by_cases e : i = acc.length
      · subst e
        rw [chr_num (by omega) (by omega), chr_same (by omega), num_same (by omega)]
        exact ⟨by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp, rfl⟩
      · rw [chr_num (by omega) (by omega), chr_far (by omega) (by omega) e, num_far (by omega) (by omega) e, num_chr (by omega) (by omega)]
        obtain ⟨x, y⟩ := h.cells i (by omega)
        exact ⟨by rw [x, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)], y⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact h.small c hc
      · rw [List.mem_singleton.mp hc]; omega
    · rw [← r]; show _ = if w % 256 = 60 then _ else _
      rw [ite_eq_right ne]; rfl
    · rw [List.length_append, List.length_singleton]; omega

/-- the '<' ends the expression -/
theorem ReadAt.found (w0 : w ≠ 0) (g0 : g = 0) (is : w % 256 = 60) :
    E = some acc ∧ ∃ ρ', Walk 12 28 ⟨ρ, at' 15, m⟩ ⟨ρ', at' 39, m⟩ ∧ ρ' 7 = adr (8 * acc.length) ∧ ρ' 28 = adr (8 * acc.length) ∧ ρ' 29 = adr 0 ∧ ρ' 11 = adr 0 ∧ ρ' 14 = adr 10 ∧ ρ' 15 = adr 2 ∧ ρ' 17 = adr 1 := by
  subst g0
  have hw := h.lt
  have r := h.rest
  have c0 : w % 256 ≠ 0 := by omega
  rw [seen_bytes hw, ite_eq_right c0] at r
  refine ⟨?_, _, regs (xs := [.jp w15 20, .on w20, .on w21, .on w22, .jp w23 28, .on w28, .jp w29 34, .on w34, .on w35, .on w36, .on w37, .on w38]) h.mem.code (by decide +kernel)
    ⟨?_, trivial, trivial, ?_, ?_, trivial, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩ rfl rfl rfl rfl, h.r7, ?_, rfl, rfl, rfl, rfl, h.r17⟩
  · rw [← r]; show (if w % 256 = 60 then _ else _) = _
    rw [ite_eq_left is]
  · show Step32.cond .ne (ρ 10) 0 = true
    rw [h.r10]; exact ne_zero w0 hw
  · show Step32.cond .eq (Step32.alu .and (ρ 10) ((255#12).signExtend 32)) (adr 0) = false
    rw [h.r10, alu_and hw, cond_eq (by omega) (by norm_num)]; exact decide_eq_false c0
  · show Step32.cond .eq (ρ 28) (adr 0) = true
    rw [h.r28]; decide
  · show Step32.cond .eq (Step32.alu .and (ρ 10) ((255#12).signExtend 32) + (0xfc4#12).signExtend 32) (adr 0) = true
    rw [h.r10, alu_and hw, adr_less (k := 60) (by decide), is]; decide
  · show ρ 7 + (0#12).signExtend 32 = _
    rw [h.r7, adr_sx (k := 0) (by decide)]; rfl

end

end Adder
