/-
Chip.Check.P16x0: the kernel checks units 0 to 1499 of feed-forward part 16 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p16_0 : pieceOK 16 (upC 16) 500 0 = true := by decide +kernel
theorem p16_1 : pieceOK 16 (upC 16) 500 1 = true := by decide +kernel
theorem p16_2 : pieceOK 16 (upC 16) 500 2 = true := by decide +kernel

end Chip.Check
