/-
Chip.Check.P16x5: the kernel checks units 7500 to 8306 of feed-forward part 16 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p16_15 : pieceOK 16 (upC 16) 500 15 = true := by decide +kernel
theorem p16_16 : pieceOK 16 (upC 16) 500 16 = true := by decide +kernel

end Chip.Check
