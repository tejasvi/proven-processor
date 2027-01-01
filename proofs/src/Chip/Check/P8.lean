/-
Chip.Check.P8: feed-forward part 8 passes the check for the machine's arithmetic.
-/
import Chip.Check.P8x0
import Chip.Check.P8x1
import Chip.Check.P8x2

namespace Chip.Check

theorem rest8 : atMost (500 * 9) (ff 8) = true ∧ restOK 8 = true := by decide +kernel
theorem part8 : partOK 8 (upC 8) = true := partOK_of rfl rfl 500 9 (fun i hi => by
  interval_cases i
  exacts [p8_0, p8_1, p8_2, p8_3, p8_4, p8_5, p8_6, p8_7, p8_8]) rest8.1 rest8.2

end Chip.Check
