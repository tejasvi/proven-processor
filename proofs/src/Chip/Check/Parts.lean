/-
Chip.Check.Parts: all feed-forward parts pass the check for the machine's arithmetic.
-/
import Chip.Check.P2
import Chip.Check.P4
import Chip.Check.P8
import Chip.Check.P10
import Chip.Check.P12
import Chip.Check.P14
import Chip.Check.P16
import Chip.Check.P18
import Chip.Check.P20
import Chip.Check.P22

namespace Chip

theorem parts_ok (l : ℕ) (h1 : 1 ≤ l) (h2 : l < 23) (e : l % 2 = 0) : partOK l (upC l) = true := by
  have : l = 2 ∨ l = 4 ∨ l = 6 ∨ l = 8 ∨ l = 10 ∨ l = 12 ∨ l = 14 ∨ l = 16 ∨ l = 18 ∨ l = 20 ∨ l = 22 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Check.part2, Check.part4, by decide +kernel, Check.part8, Check.part10, Check.part12, Check.part14, Check.part16, Check.part18, Check.part20, Check.part22]

end Chip
