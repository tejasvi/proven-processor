import RomWord
import Chip.Host

/-!
The host's word in the theorem about the machine (`Chip.romWord`) is the plain definition `RomWord.romWord`, the one that was run on all 2^32 instruction words.
-/

theorem same_word (pc : BitVec 32) (d : Step32.Decoded) : Chip.romWord pc d = RomWord.romWord pc d := by
  have o (a : Step32.Alu) : Chip.opNum a = RomWord.opNum a := by cases a <;> rfl
  have i (a : Step32.Alu) : Chip.immNum a = RomWord.immNum a := by cases a <;> rfl
  have c (a : Step32.Cond) : Chip.condNum a = RomWord.condNum a := by cases a <;> rfl
  have l (w : Step32.Width) (u : Bool) : Chip.loadNum w u = RomWord.loadNum w u := by cases w <;> cases u <;> rfl
  have s (w : Step32.Width) : Chip.storeNum w = RomWord.storeNum w := by cases w <;> rfl
  cases d with
  | inst x => cases x <;> simp only [Chip.romWord, RomWord.romWord, o, i, c, l, s] <;> rfl
  | illegal => rfl
  | outside => rfl

#print axioms same_word
