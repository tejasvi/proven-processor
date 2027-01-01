/-
Chip.Check.P14x0: the kernel checks units 0 to 1499 of feed-forward part 14 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p14_0 : pieceOK 14 (upC 14) 500 0 = true := by decide +kernel
theorem p14_1 : pieceOK 14 (upC 14) 500 1 = true := by decide +kernel
theorem p14_2 : pieceOK 14 (upC 14) 500 2 = true := by decide +kernel

end Chip.Check
