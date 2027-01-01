/-
Chip.Check.P16x4: the kernel checks units 6000 to 7499 of feed-forward part 16 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p16_12 : pieceOK 16 (upC 16) 500 12 = true := by decide +kernel
theorem p16_13 : pieceOK 16 (upC 16) 500 13 = true := by decide +kernel
theorem p16_14 : pieceOK 16 (upC 16) 500 14 = true := by decide +kernel

end Chip.Check
