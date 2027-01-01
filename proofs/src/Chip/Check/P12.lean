/-
Chip.Check.P12: feed-forward part 12 passes the check for the machine's arithmetic.
-/
import Chip.Check.P12x0
import Chip.Check.P12x1
import Chip.Check.P12x2
import Chip.Check.P12x3
import Chip.Check.P12x4

namespace Chip.Check

theorem rest12 : atMost (500 * 14) (ff 12) = true ∧ restOK 12 = true := by decide +kernel
theorem part12 : partOK 12 (upC 12) = true := partOK_of rfl rfl 500 14 (fun i hi => by
  interval_cases i
  exacts [p12_0, p12_1, p12_2, p12_3, p12_4, p12_5, p12_6, p12_7, p12_8, p12_9, p12_10, p12_11, p12_12, p12_13]) rest12.1 rest12.2

end Chip.Check
