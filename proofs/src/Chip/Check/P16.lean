/-
Chip.Check.P16: feed-forward part 16 passes the check for the machine's arithmetic.
-/
import Chip.Check.P16x0
import Chip.Check.P16x1
import Chip.Check.P16x2
import Chip.Check.P16x3
import Chip.Check.P16x4
import Chip.Check.P16x5

namespace Chip.Check

theorem rest16 : atMost (500 * 17) (ff 16) = true ∧ restOK 16 = true := by decide +kernel
theorem part16 : partOK 16 (upC 16) = true := partOK_of rfl rfl 500 17 (fun i hi => by
  interval_cases i
  exacts [p16_0, p16_1, p16_2, p16_3, p16_4, p16_5, p16_6, p16_7, p16_8, p16_9, p16_10, p16_11, p16_12, p16_13, p16_14, p16_15, p16_16]) rest16.1 rest16.2

end Chip.Check
