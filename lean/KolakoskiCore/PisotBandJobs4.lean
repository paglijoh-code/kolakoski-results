/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.PisotBandCheck

/-! # The `[HM]` band certificate, part 4 of 6

Jobs of the certificate tree for `no_pisot_in_band`, each checked by the kernel. Generated file. -/

namespace Kol.HM.Band

/-- Job 16. -/
def job16 : Job :=
  ((.split 150000000 .leaf (.branch 770 (.kid .leaf (.kid (.branch 1155 (.kid .leaf (.kid (.split
  150050000 .leaf .leaf) (.kid (.split 150050000 .leaf (.branch 1735 (.kid .leaf (.kid (.branch
  2604 (.kid .leaf (.kid (.split 150075000 .leaf .leaf) (.kid (.split 150075000 .leaf .leaf) (.kid
  (.split 150075000 .leaf .leaf) .done))))) (.kid (.split 150075000 .leaf .leaf) .done))))) (.kid
  (.split 150050000 .leaf .leaf) .done))))) (.kid (.branch 1156 (.kid .leaf (.kid (.split
  150050000 .leaf .leaf) (.kid (.split 150050000 .leaf .leaf) (.kid (.split 150050000 .leaf .leaf)
  .done))))) .done))))), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 152, 228, 342, 514],
  149900000, 150100000)

theorem job16_ok : JobOk job16 := by decide +kernel

/-- Job 18. -/
def job18 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 229,
  344, 515], 149900000, 150100000)

theorem job18_ok : JobOk job18 := by decide +kernel

/-- Job 21. -/
def job21 : Job :=
  ((.split 150050000 (.branch 1742 (.kid .leaf (.kid (.split 150025000 .leaf .leaf) (.kid (.split
  150025000 .leaf .leaf) .done)))) .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153,
  229, 344, 516, 774, 1162], 150000000, 150100000)

theorem job21_ok : JobOk job21 := by decide +kernel

/-- Job 23. -/
def job23 : Job :=
  ((.branch 1161 (.kid .leaf (.kid (.split 150050000 .leaf .leaf) (.kid (.split 150050000 .leaf
  (.branch 1744 (.kid .leaf (.kid (.split 150075000 .leaf .leaf) (.kid (.split 150075000 .leaf
  .leaf) .done))))) (.kid (.split 150050000 .leaf .leaf) .done))))), [1, 1, 1, 2, 3, 4, 6, 9, 13,
  20, 30, 45, 68, 102, 153, 229, 344, 516, 775], 150000000, 150100000)

theorem job23_ok : JobOk job23 := by decide +kernel

/-- Job 28. -/
def job28 : Job :=
  ((.branch 1750 (.kid .leaf (.kid (.split 150075000 .leaf .leaf) (.kid (.split 150075000 .leaf
  .leaf) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 230, 345, 518, 777,
  1167], 150050000, 150100000)

theorem job28_ok : JobOk job28 := by decide +kernel

/-- Job 31. -/
def job31 : Job :=
  ((.branch 235 (.kid .leaf (.kid .leaf (.kid .leaf .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21,
  31, 47, 70, 105, 157], 149900000, 150100000)

theorem job31_ok : JobOk job31 := by decide +kernel

/-- Job 32. -/
def job32 : Job :=
  ((.split 149912500 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237,
  355, 532, 798, 1196, 1793, 2688, 4029], 149900000, 149925000)

theorem job32_ok : JobOk job32 := by decide +kernel

/-- Job 44. -/
def job44 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237,
  356, 533], 149900000, 150100000)

theorem job44_ok : JobOk job44 := by decide +kernel

/-- Job 55. -/
def job55 : Job :=
  ((.branch 4642 (.kid .leaf (.kid (.branch 6960 (.kid .leaf (.kid (.split 149918750 (.branch
  10434 (.kid .leaf (.kid (.branch 15643 (.kid .leaf (.kid (.split 149915625 (.branch 23451 (.kid
  .leaf (.kid (.split 149914062 .leaf .leaf) (.kid (.split 149914062 .leaf .leaf) .done)))) .leaf)
  (.kid (.split 149915625 .leaf .leaf) .done)))) (.kid (.branch 15644 (.kid (.split 149915625
  .leaf .leaf) (.kid (.split 149915625 .leaf (.branch 23454 (.kid .leaf (.kid (.split 149917187
  .leaf .leaf) (.kid .leaf .done))))) (.kid (.split 149915625 .leaf .leaf) .done)))) .done))))
  .leaf) (.kid (.split 149918750 .leaf .leaf) .done)))) (.kid (.branch 6961 (.kid (.branch 10435
  (.kid .leaf (.kid (.split 149918750 .leaf .leaf) (.kid (.split 149918750 .leaf .leaf) (.kid
  (.split 149918750 .leaf .leaf) .done))))) (.kid (.split 149918750 .leaf .leaf) (.kid (.split
  149918750 .leaf .leaf) .done)))) .done)))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 121,
  182, 273, 409, 613, 919, 1378, 2066, 3097], 149912500, 149925000)

theorem job55_ok : JobOk job55 := by decide +kernel

/-- Job 61. -/
def job61 : Job :=
  ((.split 149950000 .leaf (.branch 920 (.kid .leaf (.kid (.branch 1380 (.kid .leaf (.kid (.split
  149975000 .leaf .leaf) (.kid (.split 149975000 .leaf .leaf) .done)))) .done)))), [1, 1, 1, 2, 3,
  5, 7, 11, 16, 24, 36, 54, 81, 121, 182, 273, 409, 614], 149900000, 150000000)

theorem job61_ok : JobOk job61 := by decide +kernel

/-- Job 66. -/
def job66 : Job :=
  ((.branch 2078 (.kid (.split 150075000 .leaf .leaf) (.kid (.split 150075000 (.branch 3118 (.kid
  .leaf (.kid (.branch 4680 (.kid (.split 150062500 .leaf .leaf) (.kid (.split 150062500 (.branch
  7023 (.kid .leaf (.kid (.split 150056250 .leaf .leaf) (.kid (.split 150056250 .leaf .leaf)
  .done)))) .leaf) (.kid (.split 150062500 .leaf .leaf) .done)))) (.kid (.split 150062500 .leaf
  (.branch 4681 (.kid .leaf (.kid (.branch 7025 (.kid .leaf (.kid (.split 150068750 .leaf .leaf)
  (.kid (.split 150068750 .leaf .leaf) .done)))) (.kid .leaf .done))))) .done)))) .leaf) (.kid
  (.split 150075000 .leaf .leaf) .done)))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 121,
  182, 273, 410, 615, 923, 1385], 150050000, 150100000)

theorem job66_ok : JobOk job66 := by decide +kernel

/-- Job 69. -/
def job69 : Job :=
  ((.branch 923 (.kid (.branch 1384 (.kid .leaf (.kid (.split 150050000 .leaf .leaf) (.kid (.split
  150050000 .leaf .leaf) (.kid (.split 150050000 .leaf .leaf) .done))))) (.kid (.split 150050000
  .leaf .leaf) (.kid (.split 150050000 .leaf .leaf) .done)))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24,
  36, 54, 81, 121, 182, 273, 410, 616], 150000000, 150100000)

theorem job69_ok : JobOk job69 := by decide +kernel

/-- Job 71. -/
def job71 : Job :=
  ((.split 149925000 .leaf .leaf), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 122, 183, 274,
  411, 616, 924, 1386], 149900000, 149950000)

theorem job71_ok : JobOk job71 := by decide +kernel

/-- Job 80. -/
def job80 : Job :=
  ((.branch 2 (.kid .leaf (.kid (.branch 4 (.kid .leaf (.kid (.branch 6 (.kid .leaf (.kid (.branch
  10 (.kid .leaf (.kid (.branch 15 (.kid .leaf (.kid (.branch 24 (.kid .leaf (.kid .leaf .done)))
  (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid
  (.branch 5 (.kid .leaf (.kid .leaf .done))) (.kid .leaf .done))))), [1, 1, 2, 2], 149900000,
  150100000)

theorem job80_ok : JobOk job80 := by decide +kernel

/-- Job 88. -/
def job88 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 229, 344,
  517], 149900000, 150100000)

theorem job88_ok : JobOk job88 := by decide +kernel

/-- Job 95. -/
def job95 : Job :=
  ((.split 150000000 .leaf (.branch 800 (.kid .leaf (.kid (.split 150050000 (.branch 1201 (.kid
  .leaf (.kid (.branch 1802 (.kid .leaf (.kid (.split 150025000 .leaf .leaf) (.kid (.split
  150025000 .leaf (.branch 2705 (.kid .leaf (.kid (.split 150037500 .leaf .leaf) (.kid (.split
  150037500 .leaf .leaf) .done))))) .done)))) (.kid .leaf .done)))) .leaf) (.kid (.split 150050000
  .leaf (.branch 1202 (.kid .leaf (.kid (.branch 1805 (.kid (.branch 2708 (.kid .leaf (.kid
  (.split 150075000 (.branch 4064 (.kid .leaf (.kid (.split 150062500 .leaf .leaf) (.kid (.split
  150062500 .leaf .leaf) .done)))) .leaf) (.kid (.split 150075000 .leaf .leaf) (.kid (.split
  150075000 .leaf .leaf) .done))))) (.kid (.split 150075000 .leaf .leaf) (.kid (.split 150075000
  .leaf .leaf) .done)))) (.kid (.split 150075000 .leaf .leaf) .done))))) .done))))), [1, 1, 2, 3,
  4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237, 356, 534], 149900000, 150100000)

theorem job95_ok : JobOk job95 := by decide +kernel

end Kol.HM.Band
