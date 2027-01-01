/-
Chip.Check.P10: feed-forward part 10 passes the check for the machine's arithmetic.
-/
import Chip.Check.P10x0
import Chip.Check.P10x1
import Chip.Check.P10x2
import Chip.Check.P10x3
import Chip.Check.P10x4
import Chip.Check.P10x5

namespace Chip.Check

theorem rest10 : atMost (500 * 17) (ff 10) = true ∧ restOK 10 = true := by decide +kernel
theorem part10 : partOK 10 (upC 10) = true := partOK_of rfl rfl 500 17 (fun i hi => by
  interval_cases i
  exacts [p10_0, p10_1, p10_2, p10_3, p10_4, p10_5, p10_6, p10_7, p10_8, p10_9, p10_10, p10_11, p10_12, p10_13, p10_14, p10_15, p10_16]) rest10.1 rest10.2

end Chip.Check
