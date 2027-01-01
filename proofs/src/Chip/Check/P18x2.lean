/-
Chip.Check.P18x2: the kernel checks units 3000 to 4499 of feed-forward part 18 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p18_6 : pieceOK 18 (upC 18) 500 6 = true := by decide +kernel
theorem p18_7 : pieceOK 18 (upC 18) 500 7 = true := by decide +kernel
theorem p18_8 : pieceOK 18 (upC 18) 500 8 = true := by decide +kernel

end Chip.Check
