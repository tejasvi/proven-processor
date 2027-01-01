/-
Chip.Check.P18: feed-forward part 18 passes the check for the machine's arithmetic.
-/
import Chip.Check.P18x0
import Chip.Check.P18x1
import Chip.Check.P18x2
import Chip.Check.P18x3
import Chip.Check.P18x4
import Chip.Check.P18x5

namespace Chip.Check

theorem rest18 : atMost (500 * 18) (ff 18) = true ∧ restOK 18 = true := by decide +kernel
theorem part18 : partOK 18 (upC 18) = true := partOK_of rfl rfl 500 18 (fun i hi => by
  interval_cases i
  exacts [p18_0, p18_1, p18_2, p18_3, p18_4, p18_5, p18_6, p18_7, p18_8, p18_9, p18_10, p18_11, p18_12, p18_13, p18_14, p18_15, p18_16, p18_17]) rest18.1 rest18.2

end Chip.Check
