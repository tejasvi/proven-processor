/-
Chip.Check.P16x3: the kernel checks units 4500 to 5999 of feed-forward part 16 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p16_9 : pieceOK 16 (upC 16) 500 9 = true := by decide +kernel
theorem p16_10 : pieceOK 16 (upC 16) 500 10 = true := by decide +kernel
theorem p16_11 : pieceOK 16 (upC 16) 500 11 = true := by decide +kernel

end Chip.Check
