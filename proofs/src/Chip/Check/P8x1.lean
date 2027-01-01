/-
Chip.Check.P8x1: the kernel checks units 1500 to 2999 of feed-forward part 8 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p8_3 : pieceOK 8 (upC 8) 500 3 = true := by decide +kernel
theorem p8_4 : pieceOK 8 (upC 8) 500 4 = true := by decide +kernel
theorem p8_5 : pieceOK 8 (upC 8) 500 5 = true := by decide +kernel

end Chip.Check
