/-
Chip.Check.A3: the kernel checks every stored row of attention part 3: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA3 : partA 3 = true := by decide +kernel
theorem outsA3 : outsB 3 = true := by decide +kernel

end Chip.Check
