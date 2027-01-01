/-
Chip.ChatSameA: the units of the circuit read only values that two positions with the same tables share (see Chip.ChatSame), each from an earlier part.
-/
import Chip.ChatSame

namespace Chip

theorem known2 : nodes2.all (knownN 2) = true := by decide +kernel
theorem known4 : nodes4.all (knownN 4) = true := by decide +kernel
theorem known8 : nodes8.all (knownN 8) = true := by decide +kernel
theorem known10 : nodes10.all (knownN 10) = true := by decide +kernel
theorem known12 : nodes12.all (knownN 12) = true := by decide +kernel
theorem known14 : nodes14.all (knownN 14) = true := by decide +kernel
theorem known16 : nodes16.all (knownN 16) = true := by decide +kernel
theorem known18 : nodes18.all (knownN 18) = true := by decide +kernel
theorem known20 : nodes20.all (knownN 20) = true := by decide +kernel

end Chip
