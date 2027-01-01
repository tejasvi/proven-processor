/-
Chip.Written: the rows that a loader writes are loaded states, and every program, every memory and all registers can be loaded.
-/
import Chip.Clean

namespace Chip

open M (Word)

/-- The states as a loader leaves them, row by row.  A loader sets every table to 0 and then writes: the program counter, the three counters of the first part, the code, the registers with
each bit in its first column, the digit 0 in the tables of the quotient, the digit file, the data memory in its first block (rows of zero words may stay empty) and the read-only data.  A tool call
in front of the start token may have set its flag, its counter and up to 80 rows of the text buffer. -/
structure Written (E : M.Env) (s : M.State) (S : States) : Prop where
  run : (∀ c, S 1 4 0 2 0 c = 0) ∨ ∃ a, ∀ c, S 1 4 0 2 0 c = bitRow 1 a c
  arm : (∀ c, S 1 5 0 2 0 c = 0) ∨ ∃ a, ∀ c, S 1 5 0 2 0 c = bitRow 1 a c
  cap : (∀ c, S 3 0 0 2 0 c = 0) ∨ ∃ k, k ≤ 80 ∧ ∀ c, S 3 0 0 2 0 c = if c = 2 then 128 * (1 / 2) ^ k else 0
  dig : ∀ j, j < 8 → ∀ x, x < 2 → ∀ r, r < 128 → ∃ a, ∀ c, S 11 j x 2 r c = bitRow 4 a c
  text : ∀ x, x < 2 → ∀ r, 1 ≤ r → r ≤ 80 → (∀ c, S 19 0 x 2 r c = 0) ∧ twoWords E.text (2 * r + x) = 0 ∨
    ∀ c, S 19 0 x 2 r c = bitRow 64 (twoWords E.text (2 * r + x)) c
  text0 : ∀ i, i < 512 → (i < 4 ∨ 324 ≤ i) → E.text i = 0
  pc : ∀ c, S 1 0 0 2 0 c = bitRow 16 s.anchor c
  cnt0 : ∀ c, S 1 1 0 2 0 c = if c = 2 then 128 * (1 / 2) ^ s.n else 0
  cnt1 : ∀ c, S 1 1 0 2 1 c = if c < 2 then 16777216 else 0
  /-- the two counters that the start token sets anew, place in the record and tokens since the last digit of a quotient: they stand at 1, or nothing is written -/
  fresh : ∀ j, j = 2 ∨ j = 3 → (∀ r, r < 2 → ∀ c, S 1 j 0 2 r c = 0) ∨
    (∀ c, S 1 j 0 2 0 c = if c = 2 then 128 else 0) ∧ ∀ c, S 1 j 0 2 1 c = if c < 2 then 16777216 else 0
  /-- the second row of the counter of caught text: nothing is written, or its constants, when a token has passed -/
  cap1 : (∀ c, S 3 0 0 2 1 c = 0) ∨ ∀ c, S 3 0 0 2 1 c = if c < 2 then 16777216 else 0
  rom : ∀ h, h < 32 → ∀ x, x < 2 → ∀ r, r < 128 → ∀ c,
    (if h < 16 then S 5 h x 2 r c else S 7 (h - 16) x 2 r c) = tableRow E.rom (2048 * h + 1024 * x) r c
  reg : ∀ p, p < 3 → ∀ r, 1 ≤ r → r < 32 → ∀ c, S 9 p 0 2 r c = regRow (s.reg r) c
  quo : ∀ h, h < 4 → ∀ x, x < 2 → ∀ c, S 9 (3 + h) x 2 0 c = bitRow 0 0 c
  drom : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → ∀ c, S 17 h x 2 r c = tableRow E.drom (2048 * h + 1024 * x) r c
  ram1 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → (∀ c, S 13 h x 2 r c = 0) ∧ s.ram (ramIdx h x r) = 0 ∨ ∀ c, S 13 h x 2 r c = bitRow 32 (s.ram (ramIdx h x r)).toNat c
  ram2 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 →
    (∀ c, S 15 h x 2 r c = 0) ∧ s.ram (ramIdx (16 + h) x r) = 0 ∨ ∀ c, S 15 h x 2 r c = bitRow 32 (s.ram (ramIdx (16 + h) x r)).toNat c
  /-- every other row of the tables of bits is empty -/
  others : ∀ l j x r, BitTable l j x → r < 128 →
    (l = 1 ∧ r ≠ 0) ∨ (l = 9 ∧ j < 3 ∧ (r = 0 ∨ 32 ≤ r)) ∨ (l = 9 ∧ 3 ≤ j ∧ r ≠ 0) ∨ (l = 19 ∧ (r = 0 ∨ 80 < r)) → ∀ c, S l j x 2 r c = 0

/-- **What a loader writes is a loaded state.** -/
theorem Written.loaded {E : M.Env} {s : M.State} {S : States} (W : Written E s S) : Loaded E s S where
  arm := W.arm
  cap := W.cap
  dig := W.dig
  text := W.text
  text0 := W.text0
  pc := W.pc
  cnt0 := W.cnt0
  cnt1 := Or.inl W.cnt1
  rom := W.rom
  drom := W.drom
  reg p hp := loaded_reg (W.reg p hp)
  quo := by
    refine ⟨fun _ => 0, fun _ => by norm_num, fun d hd c => ?_⟩
    rw [W.quo (d / 2) (by omega) (d % 2) (by omega) c]
    unfold bitRow quoRow rowOf
    by_cases h : c < 2
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]; simp [B]
  ram1 h hh x hx r hr := loaded_ram ((W.ram1 h hh x hx r hr).imp (fun ⟨a, b⟩ => ⟨funext a, b⟩) id)
  ram2 h hh x hx r hr := loaded_ram ((W.ram2 h hh x hx r hr).imp (fun ⟨a, b⟩ => ⟨funext a, b⟩) id)
  clean l j x hb := by
    have other := fun r hr => W.others l j x r hb hr
    -- a table with one row that is written
    have one : ∀ {S' : St}, (∀ r, r < 128 → r ≠ 0 → ∀ c, S' r c = 0) → ((∀ c, S' 0 c = 0) ∨ ∃ n a, ∀ c, S' 0 c = bitRow n a c) → Clean S' := fun h1 h2 =>
      clean_bitRow fun r hr => by
        by_cases h0 : r = 0
        · rw [h0]; exact h2
        · exact Or.inl (h1 r hr h0)
    rcases hb with ⟨rfl, hj, rfl⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj, hx⟩ | ⟨hl, hj, hx⟩ | ⟨rfl, rfl, hx⟩
    · refine one (fun r hr h0 => other r hr (Or.inl ⟨rfl, h0⟩)) ?_
      rcases hj with rfl | rfl | rfl
      · exact Or.inr ⟨16, _, W.pc⟩
      · exact W.run.imp id fun ⟨a, h⟩ => ⟨1, a, h⟩
      · exact W.arm.imp id fun ⟨a, h⟩ => ⟨1, a, h⟩
    · rcases hj with ⟨hj, rfl⟩ | ⟨h3, h7, hx⟩
      · refine clean_regRow (reg := s.reg) fun r hr => ?_
        by_cases h : 1 ≤ r ∧ r < 32
        · exact Or.inr ⟨_, W.reg j hj r h.1 h.2⟩
        · exact Or.inl (other r hr (Or.inr (Or.inl ⟨rfl, hj, by omega⟩)))
      · refine one (fun r hr h0 => other r hr (Or.inr (Or.inr (Or.inl ⟨rfl, h3, h0⟩)))) (Or.inr ⟨0, 0, fun c => ?_⟩)
        have := W.quo (j - 3) (by omega) x hx c
        rwa [show 3 + (j - 3) = j by omega] at this
    · exact clean_bitRow fun r hr => Or.inr ⟨4, W.dig j hj x hx r hr⟩
    · rcases hl with rfl | rfl
      · exact clean_bitRow fun r hr => (W.ram1 j hj x hx r hr).imp (fun h => h.1) fun h => ⟨32, _, h⟩
      · exact clean_bitRow fun r hr => (W.ram2 j hj x hx r hr).imp (fun h => h.1) fun h => ⟨32, _, h⟩
    · refine clean_bitRow fun r hr => ?_
      by_cases h : 1 ≤ r ∧ r ≤ 80
      · exact (W.text x hx r h.1 h.2).imp (fun h => h.1) fun h => ⟨64, _, h⟩
      · exact Or.inl (other r hr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))))

/-- the states that a loader writes -/
def loadS (E : M.Env) (s : M.State) : States := fun l j x _ r c =>
  if l = 1 then (if j = 0 then (if r = 0 then bitRow 16 s.anchor c else 0)
    else if j = 1 then (if r = 0 then (if c = 2 then 128 * (1 / 2) ^ s.n else 0) else if c < 2 then 16777216 else 0)
    else if j = 2 ∨ j = 3 then (if r = 0 then (if c = 2 then 128 else 0) else if r = 1 ∧ c < 2 then 16777216 else 0) else 0)
  else if l = 5 then tableRow E.rom (2048 * j + 1024 * x) r c
  else if l = 7 then tableRow E.rom (2048 * (16 + j) + 1024 * x) r c
  else if l = 9 then (if j < 3 then (if 1 ≤ r ∧ r < 32 then regRow (s.reg r) c else 0) else if r = 0 then bitRow 0 0 c else 0)
  else if l = 11 then bitRow 4 0 c
  else if l = 13 then bitRow 32 (s.ram (ramIdx j x r)).toNat c
  else if l = 15 then bitRow 32 (s.ram (ramIdx (16 + j) x r)).toNat c
  else if l = 17 then tableRow E.drom (2048 * j + 1024 * x) r c
  else if l = 19 then (if 1 ≤ r ∧ r ≤ 80 then bitRow 64 (twoWords E.text (2 * r + x)) c else 0)
  else 0

/-- every program, every memory and all registers can be written; the text buffer has 320 words, its other words are 0 -/
theorem written_exists (E : M.Env) (s : M.State) (ht : ∀ i, i < 512 → (i < 4 ∨ 324 ≤ i) → E.text i = 0) : Written E s (loadS E s) :=
    { run := Or.inl fun c => by simp [loadS]
      arm := Or.inl fun c => by simp [loadS]
      cap := Or.inl fun c => by simp [loadS]
      dig := fun j _ x _ r _ => ⟨0, fun c => by simp [loadS]⟩
      text := fun x _ r h1 h2 => Or.inr fun c => by simp [loadS, h1, h2]
      text0 := ht
      pc := fun c => by simp [loadS]
      cnt0 := fun c => by simp [loadS]
      cnt1 := fun c => by simp [loadS]
      fresh := fun j hj => Or.inr (by rcases hj with rfl | rfl <;> exact ⟨fun c => by simp [loadS], fun c => by simp [loadS]⟩)
      cap1 := Or.inl fun c => by simp [loadS]
      rom := fun h hh x _ r _ c => by
        by_cases h16 : h < 16
        · simp [loadS, h16]
        · simp only [h16, ite_false]
          simp [loadS, show 16 + (h - 16) = h by omega]
      reg := fun p hp r h1 h2 c => by simp [loadS, hp, h1, h2]
      quo := fun h _ x _ c => by simp [loadS]
      drom := fun h _ x _ r _ c => by simp [loadS]
      ram1 := fun h _ x _ r _ => Or.inr fun c => by simp [loadS]
      ram2 := fun h _ x _ r _ => Or.inr fun c => by simp [loadS]
      others := fun l j x r hb hr h c => by
        rcases h with ⟨rfl, h0⟩ | ⟨rfl, hj, h0⟩ | ⟨rfl, hj, h0⟩ | ⟨rfl, h0⟩
        · rcases hb with ⟨_, hj, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try omega
          rcases hj with rfl | rfl | rfl <;> simp [loadS, h0]
        · have e : loadS E s 9 j x 2 r c = if j < 3 then (if 1 ≤ r ∧ r < 32 then regRow (s.reg r) c else 0) else if r = 0 then bitRow 0 0 c else 0 := rfl
          rw [e, ite_eq_left hj, ite_eq_right (by omega)]
        · have e : loadS E s 9 j x 2 r c = if j < 3 then (if 1 ≤ r ∧ r < 32 then regRow (s.reg r) c else 0) else if r = 0 then bitRow 0 0 c else 0 := rfl
          rw [e, ite_eq_right (by omega), ite_eq_right h0]
        · have e : loadS E s 19 j x 2 r c = if 1 ≤ r ∧ r ≤ 80 then bitRow 64 (twoWords E.text (2 * r + x)) c else 0 := rfl
          rw [e, ite_eq_right (by omega)] }

/-- … so every program, every memory and all registers can be loaded -/
theorem loaded_exists (E : M.Env) (s : M.State) (ht : ∀ i, i < 512 → (i < 4 ∨ 324 ≤ i) → E.text i = 0) : Loaded E s (loadS E s) := (written_exists E s ht).loaded

end Chip
