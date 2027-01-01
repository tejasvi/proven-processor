/-
Chip.Check.P14: feed-forward part 14 passes the check for the machine's arithmetic.
-/
import Chip.Check.P14x0
import Chip.Check.P14x1
import Chip.Check.P14x2

namespace Chip.Check

theorem rest14 : atMost (500 * 8) (ff 14) = true ∧ restOK 14 = true := by decide +kernel
theorem part14 : partOK 14 (upC 14) = true := partOK_of rfl rfl 500 8 (fun i hi => by
  interval_cases i
  exacts [p14_0, p14_1, p14_2, p14_3, p14_4, p14_5, p14_6, p14_7]) rest14.1 rest14.2

end Chip.Check
