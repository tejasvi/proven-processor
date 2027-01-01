/-
Chip.Check.P8x2: the kernel checks units 3000 to 4158 of feed-forward part 8 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p8_6 : pieceOK 8 (upC 8) 500 6 = true := by decide +kernel
theorem p8_7 : pieceOK 8 (upC 8) 500 7 = true := by decide +kernel
theorem p8_8 : pieceOK 8 (upC 8) 500 8 = true := by decide +kernel

end Chip.Check
