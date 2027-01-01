/-
Chip.Check.P14x2: the kernel checks units 3000 to 3895 of feed-forward part 14 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p14_6 : pieceOK 14 (upC 14) 500 6 = true := by decide +kernel
theorem p14_7 : pieceOK 14 (upC 14) 500 7 = true := by decide +kernel

end Chip.Check
