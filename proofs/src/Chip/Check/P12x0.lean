/-
Chip.Check.P12x0: the kernel checks units 0 to 1499 of feed-forward part 12 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p12_0 : pieceOK 12 (upC 12) 500 0 = true := by decide +kernel
theorem p12_1 : pieceOK 12 (upC 12) 500 1 = true := by decide +kernel
theorem p12_2 : pieceOK 12 (upC 12) 500 2 = true := by decide +kernel

end Chip.Check
