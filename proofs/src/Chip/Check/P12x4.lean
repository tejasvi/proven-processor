/-
Chip.Check.P12x4: the kernel checks units 6000 to 6991 of feed-forward part 12 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p12_12 : pieceOK 12 (upC 12) 500 12 = true := by decide +kernel
theorem p12_13 : pieceOK 12 (upC 12) 500 13 = true := by decide +kernel

end Chip.Check
