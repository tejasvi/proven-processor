/-
Chip.Check.P8x0: the kernel checks units 0 to 1499 of feed-forward part 8 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p8_0 : pieceOK 8 (upC 8) 500 0 = true := by decide +kernel
theorem p8_1 : pieceOK 8 (upC 8) 500 1 = true := by decide +kernel
theorem p8_2 : pieceOK 8 (upC 8) 500 2 = true := by decide +kernel

end Chip.Check
