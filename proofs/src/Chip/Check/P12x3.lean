/-
Chip.Check.P12x3: the kernel checks units 4500 to 5999 of feed-forward part 12 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p12_9 : pieceOK 12 (upC 12) 500 9 = true := by decide +kernel
theorem p12_10 : pieceOK 12 (upC 12) 500 10 = true := by decide +kernel
theorem p12_11 : pieceOK 12 (upC 12) 500 11 = true := by decide +kernel

end Chip.Check
