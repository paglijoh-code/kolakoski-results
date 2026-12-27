/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.PisotBandCheck

/-! # The `[HM]` band certificate, part 6 of 6

Jobs of the certificate tree for `no_pisot_in_band`, each checked by the kernel. Generated file. -/

namespace Kol.HM.Band

/-- Job 7. -/
def job7 : Job :=
  ((.split 149956250 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151, 227,
  340, 510, 765, 1147, 1720, 2579, 3868, 5801], 149950000, 149962500)

theorem job7_ok : JobOk job7 := by decide +kernel

/-- Job 13. -/
def job13 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151, 227,
  341], 149900000, 150100000)

theorem job13_ok : JobOk job13 := by decide +kernel

/-- Job 27. -/
def job27 : Job :=
  ((.branch 1749 (.kid .leaf (.kid (.branch 2625 (.kid .leaf (.kid (.split 150075000 (.branch 3939
  (.kid .leaf (.kid (.split 150062500 .leaf .leaf) (.kid (.split 150062500 .leaf (.branch 5913
  (.kid .leaf (.kid (.split 150068750 .leaf .leaf) (.kid (.split 150068750 .leaf .leaf) .done)))))
  (.kid (.split 150062500 .leaf .leaf) .done))))) .leaf) (.kid (.split 150075000 (.branch 3940
  (.kid .leaf (.kid (.split 150062500 .leaf .leaf) (.kid (.split 150062500 .leaf .leaf) (.kid
  (.split 150062500 .leaf .leaf) .done))))) (.branch 3942 (.kid (.split 150087500 .leaf .leaf)
  (.kid (.split 150087500 .leaf .leaf) (.kid (.split 150087500 .leaf .leaf) .done))))) (.kid
  (.split 150075000 .leaf .leaf) .done))))) (.kid (.split 150075000 .leaf .leaf) .done)))), [1, 1,
  1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 230, 345, 518, 777, 1166], 150050000, 150100000)

theorem job27_ok : JobOk job27 := by decide +kernel

/-- Job 29. -/
def job29 : Job :=
  ((.split 150050000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 230,
  345, 518, 778], 150000000, 150100000)

theorem job29_ok : JobOk job29 := by decide +kernel

/-- Job 39. -/
def job39 : Job :=
  ((.split 149950000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237,
  355, 532, 798, 1198], 149900000, 150000000)

theorem job39_ok : JobOk job39 := by decide +kernel

/-- Job 45. -/
def job45 : Job :=
  ((.branch 799 (.kid .leaf (.kid (.branch 1199 (.kid (.split 149950000 .leaf .leaf) (.kid (.split
  149950000 .leaf .leaf) (.kid (.split 149950000 .leaf .leaf) .done)))) (.kid (.branch 1199 (.kid
  .leaf (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 .leaf (.branch 1800 (.kid
  .leaf (.kid (.split 149975000 .leaf .leaf) (.kid (.split 149975000 .leaf .leaf) .done))))) (.kid
  (.split 149950000 .leaf .leaf) .done))))) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47,
  70, 105, 158, 237, 356, 534], 149900000, 150000000)

theorem job45_ok : JobOk job45 := by decide +kernel

/-- Job 48. -/
def job48 : Job :=
  ((.split 150000000 .leaf (.branch 801 (.kid .leaf (.kid (.branch 1202 (.kid .leaf (.kid (.split
  150050000 .leaf .leaf) (.kid (.split 150050000 .leaf .leaf) (.kid (.split 150050000 .leaf .leaf)
  .done))))) (.kid (.split 150050000 .leaf .leaf) .done))))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31,
  47, 70, 105, 158, 237, 356, 535], 149900000, 150100000)

theorem job48_ok : JobOk job48 := by decide +kernel

/-- Job 54. -/
def job54 : Job :=
  ((.branch 4642 (.kid .leaf (.kid (.branch 6959 (.kid .leaf (.kid (.split 149906250 .leaf
  (.branch 10433 (.kid .leaf (.kid (.split 149909375 .leaf .leaf) (.kid .leaf .done))))) (.kid
  (.split 149906250 .leaf .leaf) .done)))) .done))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81,
  121, 182, 273, 409, 613, 919, 1378, 2066, 3097], 149900000, 149912500)

theorem job54_ok : JobOk job54 := by decide +kernel

/-- Job 57. -/
def job57 : Job :=
  ((.split 149950000 (.branch 2066 (.kid .leaf (.kid (.split 149925000 .leaf .leaf) (.kid (.split
  149925000 .leaf .leaf) .done)))) .leaf), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 121, 182,
  273, 409, 613, 919, 1379], 149900000, 150000000)

theorem job57_ok : JobOk job57 := by decide +kernel

/-- Job 63. -/
def job63 : Job :=
  ((.split 150050000 .leaf .leaf), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 121, 182, 273,
  410, 615, 922], 150000000, 150100000)

theorem job63_ok : JobOk job63 := by decide +kernel

/-- Job 70. -/
def job70 : Job :=
  ((.branch 2075 (.kid .leaf (.kid (.split 149925000 (.branch 3111 (.kid .leaf (.kid (.branch 4664
  (.kid .leaf (.kid (.split 149912500 .leaf .leaf) (.kid (.split 149912500 .leaf .leaf) (.kid
  (.split 149912500 .leaf .leaf) .done))))) (.kid (.branch 4665 (.kid .leaf (.kid (.split
  149912500 .leaf .leaf) (.kid (.split 149912500 .leaf (.branch 6995 (.kid .leaf (.kid (.split
  149918750 .leaf .leaf) (.kid (.split 149918750 .leaf .leaf) (.kid (.branch 10489 (.kid .leaf
  (.kid (.split 149918750 .leaf .leaf) (.kid (.split 149918750 .leaf .leaf) (.kid (.split
  149918750 .leaf .leaf) .done))))) .done)))))) (.kid (.split 149912500 .leaf .leaf) .done)))))
  .done)))) .leaf) (.kid (.split 149925000 .leaf (.branch 3113 (.kid .leaf (.kid (.split 149937500
  .leaf .leaf) (.kid (.split 149937500 .leaf .leaf) .done))))) (.kid (.split 149925000 .leaf
  .leaf) .done))))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 122, 183, 274, 411, 616, 924,
  1385], 149900000, 149950000)

theorem job70_ok : JobOk job70 := by decide +kernel

/-- Job 73. -/
def job73 : Job :=
  ((.branch 924 (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 .leaf (.branch 1386
  (.kid .leaf (.kid (.split 149975000 .leaf .leaf) (.kid (.split 149975000 .leaf .leaf) .done)))))
  (.kid (.split 149950000 .leaf .leaf) .done)))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81,
  122, 183, 274, 411, 617], 149900000, 150000000)

theorem job73_ok : JobOk job73 := by decide +kernel

/-- Job 74. -/
def job74 : Job :=
  ((.branch 616 (.kid .leaf (.kid (.split 150000000 (.branch 924 (.kid .leaf (.kid (.branch 1386
  (.kid .leaf (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 .leaf .leaf) (.kid
  (.split 149950000 .leaf .leaf) .done))))) (.kid (.split 149950000 .leaf .leaf) .done)))) .leaf)
  (.kid (.split 150000000 .leaf (.split 150050000 .leaf .leaf)) (.kid (.split 150000000 .leaf
  .leaf) .done))))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 122, 183, 274, 412], 149900000,
  150100000)

theorem job74_ok : JobOk job74 := by decide +kernel

/-- Job 82. -/
def job82 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 229, 344,
  515], 149900000, 150100000)

theorem job82_ok : JobOk job82 := by decide +kernel

/-- Job 84. -/
def job84 : Job :=
  ((.split 150050000 (.branch 1741 (.kid .leaf (.kid (.branch 2612 (.kid .leaf (.kid (.split
  150025000 (.branch 3919 (.kid .leaf (.kid (.split 150012500 (.branch 5879 (.kid .leaf (.kid
  (.split 150006250 .leaf .leaf) (.kid (.split 150006250 .leaf .leaf) .done)))) .leaf) (.kid
  (.split 150012500 .leaf .leaf) .done)))) .leaf) (.kid (.split 150025000 (.branch 3920 (.kid
  (.split 150012500 .leaf .leaf) (.kid (.split 150012500 .leaf .leaf) (.kid (.split 150012500
  .leaf .leaf) .done)))) .leaf) (.kid (.split 150025000 .leaf .leaf) .done))))) (.kid (.branch
  2613 (.kid .leaf (.kid (.split 150025000 .leaf .leaf) (.kid (.split 150025000 .leaf .leaf) (.kid
  (.split 150025000 .leaf .leaf) .done))))) .done)))) .leaf), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30,
  45, 68, 102, 153, 229, 344, 516, 774, 1161], 150000000, 150100000)

theorem job84_ok : JobOk job84 := by decide +kernel

/-- Job 96. -/
def job96 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237, 356,
  535], 149900000, 150100000)

theorem job96_ok : JobOk job96 := by decide +kernel

/-- Job 97. -/
def job97 : Job :=
  ((.branch 6 (.kid .leaf (.kid (.branch 10 (.kid .leaf (.kid .leaf .done))) (.kid .leaf
  .done)))), [1, 1, 2, 3, 5], 149900000, 150100000)

theorem job97_ok : JobOk job97 := by decide +kernel

end Kol.HM.Band
