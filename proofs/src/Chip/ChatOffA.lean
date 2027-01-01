/-
Chip.ChatOffA: no unit reads the values that tell a printed character from a start token (see Chip.ChatOff), except the marks of the two counters of a record and the mark of a caught text token.
-/
import Chip.ChatOff

namespace Chip

theorem off_cnt : ((cat 63 (fun m => [(⟨cntId m, thermo xn isJR m, 0⟩ : Node)])).all offN) = true := by decide +kernel
theorem off_owner : offN ⟨ownerId, tAnd [running] ++ tAnd [isHALT] ++ tAnd [isTCC, neg running], 0⟩ = true := by decide +kernel
theorem off4 : nodes4.all offN = true := by decide +kernel
theorem off8 : nodes8.all offN = true := by decide +kernel
theorem off10 : nodes10.all offN = true := by decide +kernel
theorem off12 : nodes12.all offN = true := by decide +kernel
theorem off14 : nodes14.all offN = true := by decide +kernel
theorem off16 : nodes16.all offN = true := by decide +kernel
theorem off18 : nodes18.all offN = true := by decide +kernel
theorem off20 : nodes20.all offN = true := by decide +kernel

end Chip
