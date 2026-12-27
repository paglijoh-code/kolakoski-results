/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.PisotBandCheck

/-! # The `[HM]` band certificate, part 3 of 6

Jobs of the certificate tree for `no_pisot_in_band`, each checked by the kernel. Generated file. -/

namespace Kol.HM.Band

/-- Job 0. -/
def job0 : Job :=
  ((.branch (-1) (.kid .leaf (.kid .zero (.kid (.branch 0 (.kid .leaf (.kid (.branch 1 (.kid .leaf
  (.kid (.branch 2 (.kid .leaf (.kid (.branch 3 (.kid .leaf (.kid (.branch 6 (.kid .leaf (.kid
  .leaf .done))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf
  .done)))) (.kid .leaf .done))))), [1, 0], 149900000, 150100000)

theorem job0_ok : JobOk job0 := by decide +kernel

/-- Job 9. -/
def job9 : Job :=
  ((.branch 3868 (.kid (.split 149962500 .leaf .leaf) (.kid (.split 149962500 .leaf (.branch 5801
  (.kid .leaf (.kid (.branch 8700 (.kid .leaf (.kid (.split 149968750 (.branch 13048 (.kid (.split
  149965625 .leaf .leaf) (.kid (.split 149965625 .leaf .leaf) (.kid (.branch 19568 (.kid .leaf
  (.kid (.split 149965625 .leaf .leaf) (.kid (.split 149965625 .leaf .leaf) (.kid (.split
  149965625 .leaf .leaf) .done))))) .done)))) .leaf) (.kid (.split 149968750 .leaf .leaf) (.kid
  (.split 149968750 .leaf .leaf) .done))))) (.kid (.split 149968750 .leaf .leaf) .done))))) (.kid
  (.split 149962500 .leaf .leaf) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151,
  227, 340, 510, 765, 1147, 1720, 2580], 149950000, 149975000)

theorem job9_ok : JobOk job9 := by decide +kernel

/-- Job 11. -/
def job11 : Job :=
  ((.branch 1720 (.kid .leaf (.kid (.split 149975000 .leaf .leaf) (.kid (.split 149975000 .leaf
  .leaf) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151, 227, 340, 510, 765,
  1148], 149950000, 150000000)

theorem job11_ok : JobOk job11 := by decide +kernel

/-- Job 17. -/
def job17 : Job :=
  ((.branch 513 (.kid (.split 150000000 .leaf .leaf) (.kid (.split 150000000 .leaf .leaf) (.kid
  (.split 150000000 .leaf .leaf) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 152,
  228, 343], 149900000, 150100000)

theorem job17_ok : JobOk job17 := by decide +kernel

/-- Job 24. -/
def job24 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 229,
  344, 517], 149900000, 150100000)

theorem job24_ok : JobOk job24 := by decide +kernel

/-- Job 36. -/
def job36 : Job :=
  ((.split 149925000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237,
  355, 532, 798, 1196, 1793, 2690], 149900000, 149950000)

theorem job36_ok : JobOk job36 := by decide +kernel

/-- Job 47. -/
def job47 : Job :=
  ((.branch 1202 (.kid .leaf (.kid (.branch 1805 (.kid (.branch 2708 (.kid .leaf (.kid (.split
  150075000 (.split 150062500 .leaf .leaf) .leaf) (.kid (.split 150075000 .leaf .leaf) (.kid
  (.split 150075000 .leaf .leaf) .done))))) (.kid (.split 150075000 .leaf (.branch 2710 (.kid
  .leaf (.kid (.branch 4067 (.kid .leaf (.kid (.split 150087500 .leaf .leaf) (.kid (.split
  150087500 .leaf (.branch 6106 (.kid .leaf (.kid (.branch 9165 (.kid .leaf (.kid (.split
  150093750 (.branch 13756 (.kid .leaf (.kid (.split 150090625 .leaf .leaf) (.kid (.split
  150090625 .leaf .leaf) .done)))) .leaf) (.kid (.split 150093750 .leaf .leaf) (.kid (.split
  150093750 .leaf .leaf) .done))))) (.kid (.split 150093750 .leaf .leaf) .done))))) (.kid (.split
  150087500 .leaf .leaf) .done))))) .done)))) (.kid (.split 150075000 .leaf .leaf) .done)))) (.kid
  (.split 150075000 .leaf .leaf) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158,
  237, 356, 534, 802], 150050000, 150100000)

theorem job47_ok : JobOk job47 := by decide +kernel

/-- Job 49. -/
def job49 : Job :=
  ((.branch 105 (.kid .leaf (.kid (.branch 158 (.kid .leaf (.kid (.branch 238 (.kid .leaf (.kid
  (.branch 357 (.kid .leaf (.kid (.split 150000000 .leaf .leaf) (.kid (.split 150000000 .leaf
  (.branch 537 (.kid .leaf (.kid (.branch 806 (.kid .leaf (.kid (.split 150050000 .leaf .leaf)
  (.kid (.split 150050000 .leaf .leaf) .done)))) (.kid (.branch 807 (.kid .leaf (.kid (.branch
  1211 (.kid .leaf (.kid (.split 150050000 .leaf .leaf) (.kid (.split 150050000 .leaf .leaf) (.kid
  (.split 150050000 .leaf .leaf) .done))))) (.kid (.branch 1212 (.kid .leaf (.kid (.split
  150050000 .leaf .leaf) (.kid (.split 150050000 .leaf (.branch 1821 (.kid .leaf (.kid (.split
  150075000 .leaf .leaf) (.kid (.split 150075000 .leaf .leaf) .done))))) (.kid (.split 150050000
  .leaf .leaf) .done))))) .done)))) .done))))) .done)))) .done))) (.kid .leaf .done)))) (.kid
  .leaf .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 71], 149900000, 150100000)

theorem job49_ok : JobOk job49 := by decide +kernel

/-- Job 50. -/
def job50 : Job :=
  ((.branch 47 (.kid .leaf (.kid (.branch 71 (.kid .leaf (.kid .leaf .done))) .done))), [1, 1, 1,
  2, 3, 4, 6, 9, 14, 21, 32], 149900000, 150100000)

theorem job50_ok : JobOk job50 := by decide +kernel

/-- Job 52. -/
def job52 : Job :=
  ((.branch 9 (.kid .leaf (.kid (.branch 14 (.kid .leaf (.kid (.branch 21 (.kid .leaf (.kid
  (.branch 33 (.kid .leaf (.kid .leaf .done))) (.kid (.branch 33 (.kid .leaf (.kid (.branch 50
  (.kid .leaf (.kid (.branch 76 (.kid .leaf (.kid .leaf .done))) (.kid .leaf .done)))) (.kid .leaf
  .done)))) (.kid .leaf .done))))) (.kid .leaf .done)))) (.kid .leaf .done)))), [1, 1, 1, 2, 3, 4,
  7], 149900000, 150100000)

theorem job52_ok : JobOk job52 := by decide +kernel

/-- Job 53. -/
def job53 : Job :=
  ((.branch 14 (.kid .leaf (.kid (.branch 22 (.kid .leaf (.kid (.branch 33 (.kid .leaf (.kid
  (.branch 51 (.kid .leaf (.kid .leaf .done))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid
  .leaf .done)))), [1, 1, 1, 2, 3, 5, 7, 10], 149900000, 150100000)

theorem job53_ok : JobOk job53 := by decide +kernel

/-- Job 58. -/
def job58 : Job :=
  ((.split 149950000 .leaf .leaf), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 121, 182, 273,
  409, 613, 919, 1380], 149900000, 150000000)

theorem job58_ok : JobOk job58 := by decide +kernel

/-- Job 62. -/
def job62 : Job :=
  ((.branch 613 (.kid .leaf (.kid (.branch 920 (.kid .leaf (.kid (.split 149950000 .leaf .leaf)
  (.kid (.split 149950000 .leaf .leaf) .done)))) (.kid (.branch 921 (.kid (.branch 1380 (.kid
  .leaf (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 .leaf .leaf) (.kid (.split
  149950000 .leaf .leaf) .done))))) (.kid (.split 149950000 .leaf (.branch 1382 (.kid .leaf (.kid
  (.split 149975000 .leaf .leaf) (.kid (.branch 2074 (.kid .leaf (.kid (.split 149975000 .leaf
  .leaf) (.kid (.split 149975000 .leaf .leaf) .done)))) .done))))) (.kid (.split 149950000 .leaf
  .leaf) .done)))) .done)))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 121, 182, 273, 410],
  149900000, 150000000)

theorem job62_ok : JobOk job62 := by decide +kernel

/-- Job 77. -/
def job77 : Job :=
  ((.split 150050000 .leaf .leaf), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 122, 183, 275,
  412, 618, 929], 150000000, 150100000)

theorem job77_ok : JobOk job77 := by decide +kernel

/-- Job 92. -/
def job92 : Job :=
  ((.split 150050000 .leaf .leaf), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 230, 345,
  518, 778], 150000000, 150100000)

theorem job92_ok : JobOk job92 := by decide +kernel

/-- Job 93. -/
def job93 : Job :=
  ((.branch 532 (.kid (.split 150000000 .leaf .leaf) (.kid (.split 150000000 (.branch 798 (.kid
  .leaf (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 .leaf .leaf) .done)))) .leaf)
  (.kid (.split 150000000 .leaf .leaf) .done)))), [1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105,
  158, 237, 355], 149900000, 150100000)

theorem job93_ok : JobOk job93 := by decide +kernel

end Kol.HM.Band
