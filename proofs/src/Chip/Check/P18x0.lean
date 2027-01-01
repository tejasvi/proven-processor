/-
Chip.Check.P18x0: the kernel checks units 0 to 1499 of feed-forward part 18 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p18_0 : pieceOK 18 (upC 18) 500 0 = true := by decide +kernel
theorem p18_1 : pieceOK 18 (upC 18) 500 1 = true := by decide +kernel
theorem p18_2 : pieceOK 18 (upC 18) 500 2 = true := by decide +kernel

end Chip.Check
