/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.PisotBandCheck

/-! # The `[HM]` band certificate, part 2 of 6

Jobs of the certificate tree for `no_pisot_in_band`, each checked by the kernel. Generated file. -/

namespace Kol.HM.Band

/-- Job 2. -/
def job2 : Job :=
  ((.branch 2 (.kid .leaf (.kid (.branch 4 (.kid .leaf (.kid .leaf .done))) (.kid (.branch 5 (.kid
  .leaf (.kid (.branch 8 (.kid .leaf (.kid .leaf .done))) (.kid .leaf .done)))) (.kid .leaf
  .done))))), [1, 1, 1, 2, 2], 149900000, 150100000)

theorem job2_ok : JobOk job2 := by decide +kernel

/-- Job 8. -/
def job8 : Job :=
  ((.split 149962500 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151, 227,
  340, 510, 765, 1147, 1720, 2579, 3869], 149950000, 149975000)

theorem job8_ok : JobOk job8 := by decide +kernel

/-- Job 12. -/
def job12 : Job :=
  ((.branch 1147 (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 .leaf .leaf) (.kid
  (.split 149950000 .leaf .leaf) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151,
  227, 340, 510, 766], 149900000, 150000000)

theorem job12_ok : JobOk job12 := by decide +kernel

/-- Job 15. -/
def job15 : Job :=
  ((.split 150000000 (.branch 768 (.kid .leaf (.kid (.split 149950000 .leaf .leaf) (.kid (.split
  149950000 .leaf .leaf) .done)))) (.branch 769 (.kid .leaf (.kid (.split 150050000 (.branch 1154
  (.kid .leaf (.kid (.branch 1732 (.kid .leaf (.kid (.split 150025000 .leaf .leaf) (.kid (.split
  150025000 .leaf .leaf) .done)))) (.kid .leaf .done)))) .leaf) (.kid (.split 150050000 .leaf
  .leaf) .done))))), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 152, 228, 342, 513],
  149900000, 150100000)

theorem job15_ok : JobOk job15 := by decide +kernel

/-- Job 22. -/
def job22 : Job :=
  ((.split 150050000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 229,
  344, 516, 774, 1163], 150000000, 150100000)

theorem job22_ok : JobOk job22 := by decide +kernel

/-- Job 34. -/
def job34 : Job :=
  ((.split 149912500 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237,
  355, 532, 798, 1196, 1793, 2688, 4031], 149900000, 149925000)

theorem job34_ok : JobOk job34 := by decide +kernel

/-- Job 42. -/
def job42 : Job :=
  ((.branch 799 (.kid .leaf (.kid (.split 150050000 (.branch 1199 (.kid .leaf (.kid (.split
  150025000 .leaf .leaf) (.kid (.branch 1800 (.kid .leaf (.kid (.split 150025000 .leaf .leaf)
  (.kid (.split 150025000 .leaf .leaf) .done)))) .done)))) .leaf) (.kid (.split 150050000 .leaf
  .leaf) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237, 355, 533],
  150000000, 150100000)

theorem job42_ok : JobOk job42 := by decide +kernel

/-- Job 51. -/
def job51 : Job :=
  ((.branch 14 (.kid .leaf (.kid .leaf .done))), [1, 1, 1, 2, 3, 4, 6, 10], 149900000, 150100000)

theorem job51_ok : JobOk job51 := by decide +kernel

/-- Job 59. -/
def job59 : Job :=
  ((.branch 1378 (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 (.split 149925000
  .leaf .leaf) .leaf) (.kid (.split 149950000 (.branch 2067 (.kid .leaf (.kid (.split 149925000
  .leaf .leaf) (.kid (.split 149925000 .leaf .leaf) .done)))) (.branch 2068 (.kid .leaf (.kid
  (.split 149975000 .leaf .leaf) (.kid (.split 149975000 .leaf .leaf) (.kid (.split 149975000
  .leaf .leaf) .done)))))) (.kid (.split 149950000 .leaf .leaf) .done))))), [1, 1, 1, 2, 3, 5, 7,
  11, 16, 24, 36, 54, 81, 121, 182, 273, 409, 613, 920], 149900000, 150000000)

theorem job59_ok : JobOk job59 := by decide +kernel

/-- Job 65. -/
def job65 : Job :=
  ((.branch 2076 (.kid .leaf (.kid (.split 150025000 .leaf .leaf) (.kid (.split 150025000 .leaf
  (.branch 3117 (.kid (.split 150037500 .leaf .leaf) (.kid (.split 150037500 .leaf (.branch 4677
  (.kid .leaf (.kid (.branch 7018 (.kid .leaf (.kid (.split 150043750 (.branch 10530 (.kid .leaf
  (.kid (.branch 15800 (.kid .leaf (.kid (.split 150040625 (.branch 23707 (.kid (.split 150039062
  .leaf .leaf) (.kid (.split 150039062 .leaf .leaf) .done))) .leaf) (.kid (.split 150040625 .leaf
  .leaf) .done)))) (.kid (.branch 15801 (.kid .leaf (.kid (.split 150040625 .leaf .leaf) (.kid
  (.split 150040625 .leaf .leaf) .done)))) .done)))) .leaf) (.kid (.split 150043750 .leaf .leaf)
  .done)))) (.kid (.branch 7019 (.kid .leaf (.kid (.split 150043750 .leaf .leaf) (.kid (.split
  150043750 .leaf .leaf) .done)))) .done))))) (.kid (.split 150037500 .leaf .leaf) .done)))))
  (.kid (.split 150025000 .leaf .leaf) .done))))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81,
  121, 182, 273, 410, 615, 923, 1385], 150000000, 150050000)

theorem job65_ok : JobOk job65 := by decide +kernel

/-- Job 72. -/
def job72 : Job :=
  ((.split 149950000 .leaf .leaf), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 122, 183, 274,
  411, 616, 925], 149900000, 150000000)

theorem job72_ok : JobOk job72 := by decide +kernel

/-- Job 79. -/
def job79 : Job :=
  ((.split 150000000 .leaf (.branch 618 (.kid .leaf (.kid (.branch 928 (.kid .leaf (.kid (.split
  150050000 .leaf .leaf) (.kid (.split 150050000 .leaf .leaf) .done)))) (.kid (.branch 929 (.kid
  .leaf (.kid (.split 150050000 .leaf (.branch 1395 (.kid .leaf (.kid (.branch 2094 (.kid (.branch
  3142 (.kid .leaf (.kid (.split 150075000 .leaf .leaf) (.kid (.split 150075000 .leaf .leaf) (.kid
  (.split 150075000 .leaf .leaf) .done))))) (.kid (.split 150075000 .leaf .leaf) (.kid (.split
  150075000 .leaf .leaf) .done)))) (.kid (.branch 2095 (.kid .leaf (.kid (.split 150075000 .leaf
  .leaf) (.kid (.split 150075000 .leaf .leaf) .done)))) .done))))) (.kid (.split 150050000 .leaf
  .leaf) .done)))) .done))))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 122, 183, 275, 413],
  149900000, 150100000)

theorem job79_ok : JobOk job79 := by decide +kernel

/-- Job 83. -/
def job83 : Job :=
  ((.branch 772 (.kid .leaf (.kid (.branch 1158 (.kid .leaf (.kid (.split 149950000 .leaf .leaf)
  (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 .leaf .leaf) .done))))) (.kid
  (.split 149950000 .leaf .leaf) .done)))), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153,
  229, 344, 516], 149900000, 150000000)

theorem job83_ok : JobOk job83 := by decide +kernel

/-- Job 85. -/
def job85 : Job :=
  ((.split 150050000 (.branch 1742 (.kid .leaf (.kid (.split 150025000 .leaf .leaf) (.kid (.split
  150025000 .leaf .leaf) .done)))) .leaf), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153,
  229, 344, 516, 774, 1162], 150000000, 150100000)

theorem job85_ok : JobOk job85 := by decide +kernel

/-- Job 89. -/
def job89 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 230, 344],
  149900000, 150100000)

theorem job89_ok : JobOk job89 := by decide +kernel

/-- Job 90. -/
def job90 : Job :=
  ((.branch 1749 (.kid .leaf (.kid (.branch 2625 (.kid .leaf (.kid (.split 150075000 (.branch 3939
  (.kid .leaf (.kid (.split 150062500 .leaf .leaf) (.kid (.split 150062500 .leaf (.branch 5913
  (.kid .leaf (.kid (.split 150068750 .leaf .leaf) (.kid (.split 150068750 .leaf .leaf) .done)))))
  (.kid (.split 150062500 .leaf .leaf) .done))))) .leaf) (.kid (.split 150075000 (.branch 3940
  (.kid .leaf (.kid (.split 150062500 .leaf .leaf) (.kid (.split 150062500 .leaf .leaf) (.kid
  (.split 150062500 .leaf .leaf) .done))))) (.branch 3942 (.kid (.split 150087500 .leaf .leaf)
  (.kid (.split 150087500 .leaf .leaf) (.kid (.split 150087500 .leaf .leaf) .done))))) (.kid
  (.split 150075000 .leaf .leaf) .done))))) (.kid (.split 150075000 .leaf .leaf) .done)))), [1, 1,
  2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 230, 345, 518, 777, 1166], 150050000, 150100000)

theorem job90_ok : JobOk job90 := by decide +kernel

end Kol.HM.Band
