/-
Chip.Check.A13: the kernel checks every stored row of attention part 13: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA13 : partA 13 = true := by decide +kernel
theorem outsA13 : outsB 13 = true := by decide +kernel

end Chip.Check
