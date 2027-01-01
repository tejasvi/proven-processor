/-
Chip.Check.P16x1: the kernel checks units 1500 to 2999 of feed-forward part 16 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p16_3 : pieceOK 16 (upC 16) 500 3 = true := by decide +kernel
theorem p16_4 : pieceOK 16 (upC 16) 500 4 = true := by decide +kernel
theorem p16_5 : pieceOK 16 (upC 16) 500 5 = true := by decide +kernel

end Chip.Check
