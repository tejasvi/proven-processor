/-
Chip.ChatOffB: no head of the data memory reads the values that tell a printed character from a start token (see Chip.ChatOff).
-/
import Chip.ChatOff

namespace Chip

theorem offH13 : heads13.all offH = true := by decide +kernel
theorem offH15 : heads15.all offH = true := by decide +kernel

end Chip
