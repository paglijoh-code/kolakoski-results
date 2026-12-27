/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.PisotBandCheck

/-! # The `[HM]` band certificate, part 5 of 6

Jobs of the certificate tree for `no_pisot_in_band`, each checked by the kernel. Generated file. -/

namespace Kol.HM.Band

/-- Job 1. -/
def job1 : Job :=
  ((.branch 1 (.kid .leaf (.kid (.branch 2 (.kid .leaf (.kid (.branch 3 (.kid .leaf (.kid (.branch
  5 (.kid .leaf (.kid (.branch 8 (.kid .leaf (.kid (.branch 13 (.kid .leaf (.kid .leaf .done)))
  (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid (.branch 6 (.kid .leaf (.kid (.branch 10 (.kid
  .leaf (.kid (.branch 15 (.kid .leaf (.kid (.branch 24 (.kid .leaf (.kid .leaf .done))) (.kid
  .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done))))) (.kid .leaf
  .done)))) (.kid .leaf .done)))), [1, 1, 1, 1], 149900000, 150100000)

theorem job1_ok : JobOk job1 := by decide +kernel

/-- Job 4. -/
def job4 : Job :=
  ((.split 149956250 (.branch 13041 (.kid (.branch 19554 (.kid .leaf (.kid (.split 149953125 .leaf
  .leaf) (.kid (.split 149953125 .leaf .leaf) (.kid (.split 149953125 .leaf .leaf) .done)))))
  (.kid (.split 149953125 .leaf .leaf) (.kid (.branch 19556 (.kid .leaf (.kid (.split 149953125
  .leaf .leaf) (.kid (.split 149953125 .leaf .leaf) (.kid (.split 149953125 .leaf .leaf)
  .done))))) .done)))) .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151, 227, 340,
  510, 765, 1147, 1720, 2579, 3868, 5800, 8697], 149950000, 149962500)

theorem job4_ok : JobOk job4 := by decide +kernel

/-- Job 6. -/
def job6 : Job :=
  ((.split 149956250 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151, 227,
  340, 510, 765, 1147, 1720, 2579, 3868, 5800, 8699], 149950000, 149962500)

theorem job6_ok : JobOk job6 := by decide +kernel

/-- Job 10. -/
def job10 : Job :=
  ((.split 149975000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151, 227,
  340, 510, 765, 1147, 1721], 149950000, 150000000)

theorem job10_ok : JobOk job10 := by decide +kernel

/-- Job 20. -/
def job20 : Job :=
  ((.split 150050000 (.branch 1741 (.kid .leaf (.kid (.split 150025000 (.branch 2612 (.kid .leaf
  (.kid (.branch 3919 (.kid .leaf (.kid (.split 150012500 (.branch 5879 (.kid .leaf (.kid (.split
  150006250 .leaf .leaf) (.kid (.split 150006250 .leaf .leaf) .done)))) .leaf) (.kid (.split
  150012500 .leaf .leaf) .done)))) (.kid (.branch 3920 (.kid (.split 150012500 .leaf .leaf) (.kid
  (.split 150012500 .leaf .leaf) (.kid (.split 150012500 .leaf .leaf) .done)))) .done)))) .leaf)
  (.kid (.branch 2613 (.kid .leaf (.kid (.split 150025000 .leaf .leaf) (.kid (.split 150025000
  .leaf (.split 150037500 .leaf .leaf)) (.kid (.split 150025000 .leaf .leaf) .done))))) .done))))
  .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 229, 344, 516, 774, 1161],
  150000000, 150100000)

theorem job20_ok : JobOk job20 := by decide +kernel

/-- Job 25. -/
def job25 : Job :=
  ((.branch 516 (.kid .leaf (.kid (.split 150000000 .leaf .leaf) (.kid (.branch 775 (.kid (.split
  150000000 .leaf .leaf) (.kid (.split 150000000 .leaf .leaf) (.kid (.split 150000000 .leaf .leaf)
  (.kid (.split 150000000 .leaf .leaf) .done))))) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30,
  45, 68, 102, 153, 229, 345], 149900000, 150100000)

theorem job25_ok : JobOk job25 := by decide +kernel

/-- Job 26. -/
def job26 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 230,
  344], 149900000, 150100000)

theorem job26_ok : JobOk job26 := by decide +kernel

/-- Job 33. -/
def job33 : Job :=
  ((.split 149912500 (.branch 6040 (.kid .leaf (.kid (.branch 9054 (.kid .leaf (.kid (.split
  149906250 .leaf .leaf) (.kid (.split 149906250 .leaf (.branch 13575 (.kid .leaf (.kid (.split
  149909375 .leaf .leaf) (.kid (.branch 20351 (.kid .leaf (.kid (.split 149909375 .leaf .leaf)
  (.kid (.split 149909375 .leaf .leaf) (.kid (.split 149909375 .leaf .leaf) .done))))) .done)))))
  (.kid (.split 149906250 .leaf .leaf) .done))))) (.kid (.branch 9055 (.kid .leaf (.kid (.split
  149906250 .leaf .leaf) (.kid (.split 149906250 .leaf .leaf) (.kid (.split 149906250 .leaf .leaf)
  .done))))) .done)))) (.branch 6041 (.kid .leaf (.kid (.split 149918750 .leaf .leaf) (.kid
  (.branch 9058 (.kid (.split 149918750 .leaf .leaf) (.kid (.split 149918750 .leaf .leaf) (.kid
  (.split 149918750 .leaf .leaf) .done)))) .done))))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47,
  70, 105, 158, 237, 355, 532, 798, 1196, 1793, 2688, 4030], 149900000, 149925000)

theorem job33_ok : JobOk job33 := by decide +kernel

/-- Job 37. -/
def job37 : Job :=
  ((.split 149925000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237,
  355, 532, 798, 1196, 1794], 149900000, 149950000)

theorem job37_ok : JobOk job37 := by decide +kernel

/-- Job 40. -/
def job40 : Job :=
  ((.branch 1196 (.kid .leaf (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 .leaf
  .leaf) (.kid (.split 149950000 .leaf .leaf) .done))))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47,
  70, 105, 158, 237, 355, 532, 799], 149900000, 150000000)

theorem job40_ok : JobOk job40 := by decide +kernel

/-- Job 60. -/
def job60 : Job :=
  ((.split 149950000 .leaf .leaf), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 121, 182, 273,
  409, 613, 921], 149900000, 150000000)

theorem job60_ok : JobOk job60 := by decide +kernel

/-- Job 64. -/
def job64 : Job :=
  ((.branch 2075 (.kid .leaf (.kid (.split 150025000 .leaf .leaf) (.kid (.split 150025000 .leaf
  .leaf) (.kid (.split 150025000 .leaf .leaf) .done))))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36,
  54, 81, 121, 182, 273, 410, 615, 923, 1384], 150000000, 150050000)

theorem job64_ok : JobOk job64 := by decide +kernel

/-- Job 67. -/
def job67 : Job :=
  ((.branch 2078 (.kid .leaf (.kid (.split 150075000 .leaf .leaf) (.kid (.split 150075000 .leaf
  (.branch 3121 (.kid .leaf (.kid (.branch 4684 (.kid .leaf (.kid (.split 150087500 .leaf .leaf)
  (.kid (.split 150087500 .leaf (.branch 7032 (.kid .leaf (.kid (.branch 10555 (.kid .leaf (.kid
  (.split 150093750 (.branch 15842 (.kid .leaf (.kid (.split 150090625 .leaf .leaf) (.kid (.split
  150090625 .leaf .leaf) (.kid (.split 150090625 .leaf .leaf) .done))))) .leaf) (.kid (.split
  150093750 .leaf .leaf) (.kid (.split 150093750 .leaf .leaf) .done))))) (.kid (.split 150093750
  .leaf .leaf) .done))))) (.kid (.split 150087500 .leaf .leaf) .done))))) (.kid (.branch 4685
  (.kid .leaf (.kid (.split 150087500 .leaf .leaf) (.kid (.split 150087500 .leaf .leaf) (.kid
  (.split 150087500 .leaf .leaf) .done))))) .done))))) (.kid (.split 150075000 .leaf .leaf)
  .done))))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 121, 182, 273, 410, 615, 923, 1386],
  150050000, 150100000)

theorem job67_ok : JobOk job67 := by decide +kernel

/-- Job 78. -/
def job78 : Job :=
  ((.split 150050000 .leaf .leaf), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 122, 183, 275,
  412, 619], 150000000, 150100000)

theorem job78_ok : JobOk job78 := by decide +kernel

/-- Job 87. -/
def job87 : Job :=
  ((.branch 1161 (.kid .leaf (.kid (.split 150050000 .leaf .leaf) (.kid (.split 150050000 .leaf
  (.branch 1744 (.kid .leaf (.kid (.split 150075000 .leaf .leaf) (.kid (.split 150075000 .leaf
  .leaf) .done))))) (.kid (.split 150050000 .leaf .leaf) .done))))), [1, 1, 2, 3, 4, 6, 9, 13, 20,
  30, 45, 68, 102, 153, 229, 344, 516, 775], 150000000, 150100000)

theorem job87_ok : JobOk job87 := by decide +kernel

/-- Job 91. -/
def job91 : Job :=
  ((.branch 1750 (.kid .leaf (.kid (.split 150075000 .leaf .leaf) (.kid (.split 150075000 .leaf
  .leaf) .done)))), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 230, 345, 518, 777, 1167],
  150050000, 150100000)

theorem job91_ok : JobOk job91 := by decide +kernel

/-- Job 94. -/
def job94 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237, 356,
  533], 149900000, 150100000)

theorem job94_ok : JobOk job94 := by decide +kernel

end Kol.HM.Band
