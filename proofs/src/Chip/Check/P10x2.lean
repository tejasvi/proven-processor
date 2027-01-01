/-
Chip.Check.P10x2: the kernel checks units 3000 to 4499 of feed-forward part 10 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p10_6 : pieceOK 10 (upC 10) 500 6 = true := by decide +kernel
theorem p10_7 : pieceOK 10 (upC 10) 500 7 = true := by decide +kernel
theorem p10_8 : pieceOK 10 (upC 10) 500 8 = true := by decide +kernel

end Chip.Check
