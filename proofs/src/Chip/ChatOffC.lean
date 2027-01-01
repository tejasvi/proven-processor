/-
Chip.ChatOffC: no other head reads the values that tell a printed character from a start token (see Chip.ChatOff), except the two counters of a record, the run flag, and the head of the text buffer for the row that it writes; and no
head at all reads them at an earlier token.
-/
import Chip.ChatOff
import Chip.Exit

namespace Chip

theorem offH1 : ([0, 1, 5].all fun j => (heads1[j]?).all offH) = true := by decide +kernel
theorem offH3 : heads3.all offH = true := by decide +kernel
theorem offH5 : heads5.all offH = true := by decide +kernel
theorem offH7 : heads7.all offH = true := by decide +kernel
theorem offH9 : heads9.all offH = true := by decide +kernel
theorem offH11 : heads11.all offH = true := by decide +kernel
theorem offH17 : heads17.all offH = true := by decide +kernel
theorem offH19 : (textHead.q.all offC && textHead.k.all offC && textHead.vh.all fun v => offF v.a && offF v.b && v.z.all fun p => offF p.2) = true := by decide +kernel
theorem lag1 : heads1.all lagH = true := by decide +kernel
theorem lag19 : heads19.all lagH = true := by decide +kernel

/-- the units of the code columns read none of them either, so a printed character tells the same next token as a start token in its place -/
theorem off_exit : ((List.range 21).all fun i => (exitU i).all fun u => offF u.a && offF u.b) = true := by decide +kernel

end Chip
