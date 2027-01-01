/-
Chip.Check.Trans: the kernel checks that between two parts every column keeps its value or gets a new one that is placed there.
-/
import Chip.Circuit

namespace Chip.Check

theorem trans3 : chkTrans T0 3 62 1346 = true := by decide +kernel
theorem trans4 : chkTrans T0 4 62 1346 = true := by decide +kernel
theorem trans5 : chkTrans T0 5 62 1346 = true := by decide +kernel
theorem trans6 : chkTrans T0 6 62 1346 = true := by decide +kernel
theorem trans7 : chkTrans T0 7 62 1346 = true := by decide +kernel
theorem trans8 : chkTrans T0 8 62 1346 = true := by decide +kernel
theorem trans9 : chkTrans T0 9 62 1346 = true := by decide +kernel
theorem trans10 : chkTrans T0 10 62 1346 = true := by decide +kernel
theorem trans11 : chkTrans T0 11 62 1346 = true := by decide +kernel
theorem trans12 : chkTrans T0 12 62 1346 = true := by decide +kernel
theorem trans13 : chkTrans T0 13 62 1346 = true := by decide +kernel
theorem trans14 : chkTrans T0 14 62 1346 = true := by decide +kernel
theorem trans15 : chkTrans T0 15 62 1346 = true := by decide +kernel
theorem trans16 : chkTrans T0 16 62 1346 = true := by decide +kernel
theorem trans17 : chkTrans T0 17 62 1346 = true := by decide +kernel
theorem trans18 : chkTrans T0 18 62 1346 = true := by decide +kernel
theorem trans19 : chkTrans T0 19 62 1346 = true := by decide +kernel
theorem trans20 : chkTrans T0 20 62 1346 = true := by decide +kernel
theorem trans21 : chkTrans T0 21 62 1346 = true := by decide +kernel
theorem level_none : T0.level 4095 = 0 := by decide +kernel

end Chip.Check
