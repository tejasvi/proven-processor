/-
Chip.Check.P12x2: the kernel checks units 3000 to 4499 of feed-forward part 12 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p12_6 : pieceOK 12 (upC 12) 500 6 = true := by decide +kernel
theorem p12_7 : pieceOK 12 (upC 12) 500 7 = true := by decide +kernel
theorem p12_8 : pieceOK 12 (upC 12) 500 8 = true := by decide +kernel

end Chip.Check
