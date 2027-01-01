/-
Chip.Check.P16x2: the kernel checks units 3000 to 4499 of feed-forward part 16 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p16_6 : pieceOK 16 (upC 16) 500 6 = true := by decide +kernel
theorem p16_7 : pieceOK 16 (upC 16) 500 7 = true := by decide +kernel
theorem p16_8 : pieceOK 16 (upC 16) 500 8 = true := by decide +kernel

end Chip.Check
