/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.PisotBandCheck

/-! # The `[HM]` band certificate, part 1 of 6

Jobs of the certificate tree for `no_pisot_in_band`, each checked by the kernel. Generated file. -/

namespace Kol.HM.Band

/-- Job 3. -/
def job3 : Job :=
  ((.branch 1146 (.kid .leaf (.kid (.split 149925000 .leaf .leaf) .done))), [1, 1, 1, 2, 3, 4, 6,
  9, 13, 20, 30, 45, 67, 101, 151, 227, 340, 510, 765], 149900000, 149950000)

theorem job3_ok : JobOk job3 := by decide +kernel

/-- Job 5. -/
def job5 : Job :=
  ((.split 149956250 .leaf (.branch 13042 (.kid .leaf (.kid (.branch 19558 (.kid .leaf (.kid
  (.split 149959375 (.split 149957812 .leaf .leaf) .leaf) (.kid (.split 149959375 (.branch 29330
  (.kid .leaf (.kid (.branch 43983 (.kid .leaf (.kid (.split 149957812 .leaf .leaf) (.kid (.split
  149957812 .leaf .leaf) (.kid (.split 149957812 .leaf .leaf) .done))))) (.kid (.split 149957812
  .leaf .leaf) .done)))) .leaf) (.kid (.split 149959375 .leaf .leaf) .done))))) (.kid (.split
  149959375 .leaf .leaf) .done))))), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 151, 227,
  340, 510, 765, 1147, 1720, 2579, 3868, 5800, 8698], 149950000, 149962500)

theorem job5_ok : JobOk job5 := by decide +kernel

/-- Job 14. -/
def job14 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67, 101, 152, 228,
  342, 512], 149900000, 150100000)

theorem job14_ok : JobOk job14 := by decide +kernel

/-- Job 19. -/
def job19 : Job :=
  ((.branch 772 (.kid .leaf (.kid (.branch 1158 (.kid .leaf (.kid (.split 149950000 .leaf .leaf)
  (.kid (.split 149950000 .leaf .leaf) (.kid (.split 149950000 .leaf .leaf) .done))))) (.kid
  (.split 149950000 .leaf (.branch 1160 (.kid .leaf (.kid (.branch 1740 (.kid .leaf (.kid (.split
  149975000 .leaf .leaf) (.kid (.split 149975000 .leaf .leaf) .done)))) .done)))) .done)))), [1,
  1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 229, 344, 516], 149900000, 150000000)

theorem job19_ok : JobOk job19 := by decide +kernel

/-- Job 30. -/
def job30 : Job :=
  ((.branch 30 (.kid .leaf (.kid .leaf .done))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 20], 149900000,
  150100000)

theorem job30_ok : JobOk job30 := by decide +kernel

/-- Job 35. -/
def job35 : Job :=
  ((.split 149925000 (.branch 4029 (.kid .leaf (.kid (.split 149912500 .leaf .leaf) (.kid (.split
  149912500 .leaf .leaf) (.kid (.split 149912500 .leaf .leaf) .done))))) .leaf), [1, 1, 1, 2, 3,
  4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237, 355, 532, 798, 1196, 1793, 2689], 149900000,
  149950000)

theorem job35_ok : JobOk job35 := by decide +kernel

/-- Job 38. -/
def job38 : Job :=
  ((.split 149950000 (.branch 1793 (.kid .leaf (.kid (.split 149925000 .leaf .leaf) (.kid (.split
  149925000 .leaf .leaf) .done)))) .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158,
  237, 355, 532, 798, 1197], 149900000, 150000000)

theorem job38_ok : JobOk job38 := by decide +kernel

/-- Job 41. -/
def job41 : Job :=
  ((.branch 798 (.kid .leaf (.kid (.split 149950000 .leaf (.branch 1197 (.kid .leaf (.kid (.branch
  1796 (.kid .leaf (.kid (.split 149975000 (.branch 2694 (.kid .leaf (.kid (.split 149962500 .leaf
  .leaf) (.kid .leaf .done)))) .leaf) (.kid (.split 149975000 .leaf .leaf) .done)))) (.kid
  (.branch 1797 (.kid .leaf (.kid (.split 149975000 .leaf (.branch 2696 (.kid .leaf (.kid (.split
  149987500 .leaf .leaf) (.kid (.branch 4045 (.kid .leaf (.kid (.split 149987500 .leaf .leaf)
  (.kid (.split 149987500 .leaf .leaf) .done)))) .done))))) (.kid (.branch 2696 (.kid .leaf (.kid
  (.split 149975000 .leaf .leaf) (.kid (.split 149975000 .leaf (.branch 4045 (.kid .leaf (.kid
  (.split 149987500 .leaf .leaf) (.kid (.split 149987500 .leaf .leaf) (.kid (.split 149987500
  .leaf .leaf) .done)))))) (.kid (.split 149975000 .leaf .leaf) .done))))) .done)))) .done)))))
  (.kid (.split 149950000 .leaf .leaf) .done)))), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70,
  105, 158, 237, 355, 533], 149900000, 150000000)

theorem job41_ok : JobOk job41 := by decide +kernel

/-- Job 43. -/
def job43 : Job :=
  ((.split 150000000 .leaf .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158, 237,
  355, 534], 149900000, 150100000)

theorem job43_ok : JobOk job43 := by decide +kernel

/-- Job 46. -/
def job46 : Job :=
  ((.split 150050000 (.branch 1201 (.kid .leaf (.kid (.branch 1802 (.kid .leaf (.kid (.split
  150025000 (.branch 2704 (.kid .leaf (.kid (.branch 4056 (.kid .leaf (.kid (.split 150012500
  .leaf .leaf) (.kid (.split 150012500 .leaf (.branch 6087 (.kid .leaf (.kid (.split 150018750
  .leaf .leaf) (.kid (.branch 9133 (.kid (.split 150018750 .leaf .leaf) (.kid (.split 150018750
  .leaf .leaf) (.kid (.split 150018750 .leaf .leaf) .done)))) .done))))) (.kid (.split 150012500
  .leaf .leaf) .done))))) (.kid .leaf .done)))) .leaf) (.kid (.split 150025000 .leaf (.branch 2705
  (.kid .leaf (.kid (.split 150037500 .leaf .leaf) (.kid (.split 150037500 .leaf .leaf) .done)))))
  .done)))) (.kid .leaf .done)))) .leaf), [1, 1, 1, 2, 3, 4, 6, 9, 14, 21, 31, 47, 70, 105, 158,
  237, 356, 534, 801], 150000000, 150100000)

theorem job46_ok : JobOk job46 := by decide +kernel

/-- Job 56. -/
def job56 : Job :=
  ((.branch 4642 (.kid .leaf (.kid (.split 149912500 .leaf .leaf) (.kid (.split 149912500 .leaf
  (.branch 6961 (.kid .leaf (.kid (.split 149918750 .leaf .leaf) (.kid (.split 149918750 .leaf
  .leaf) .done))))) (.kid (.split 149912500 .leaf .leaf) .done))))), [1, 1, 1, 2, 3, 5, 7, 11, 16,
  24, 36, 54, 81, 121, 182, 273, 409, 613, 919, 1378, 2066, 3098], 149900000, 149925000)

theorem job56_ok : JobOk job56 := by decide +kernel

/-- Job 68. -/
def job68 : Job :=
  ((.split 150050000 .leaf .leaf), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 121, 182, 273,
  410, 615, 924], 150000000, 150100000)

theorem job68_ok : JobOk job68 := by decide +kernel

/-- Job 75. -/
def job75 : Job :=
  ((.branch 1390 (.kid .leaf (.kid (.split 150050000 (.branch 2086 (.kid .leaf (.kid (.split
  150025000 (.branch 3129 (.kid .leaf (.kid (.branch 4694 (.kid .leaf (.kid (.split 150012500
  .leaf .leaf) (.kid (.split 150012500 .leaf .leaf) (.kid (.split 150012500 .leaf .leaf)
  .done))))) (.kid (.branch 4695 (.kid .leaf (.kid (.split 150012500 .leaf .leaf) (.kid (.split
  150012500 .leaf (.split 150018750 .leaf .leaf)) (.kid (.split 150012500 .leaf .leaf) .done)))))
  .done)))) .leaf) (.kid (.split 150025000 .leaf .leaf) .done)))) .leaf) (.kid (.split 150050000
  (.branch 2087 (.kid (.split 150025000 .leaf .leaf) (.kid (.split 150025000 .leaf .leaf) (.kid
  (.split 150025000 .leaf .leaf) .done)))) .leaf) (.kid (.split 150050000 .leaf .leaf) .done))))),
  [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 122, 183, 275, 412, 618, 927], 150000000,
  150100000)

theorem job75_ok : JobOk job75 := by decide +kernel

/-- Job 76. -/
def job76 : Job :=
  ((.branch 1391 (.kid (.split 150050000 .leaf .leaf) (.kid (.split 150050000 (.split 150025000
  .leaf .leaf) .leaf) (.kid (.split 150050000 .leaf (.split 150075000 .leaf .leaf)) (.kid (.split
  150050000 .leaf .leaf) .done))))), [1, 1, 1, 2, 3, 5, 7, 11, 16, 24, 36, 54, 81, 122, 183, 275,
  412, 618, 928], 150000000, 150100000)

theorem job76_ok : JobOk job76 := by decide +kernel

/-- Job 81. -/
def job81 : Job :=
  ((.branch 100 (.kid .leaf (.kid (.branch 151 (.kid .leaf (.kid .leaf .done))) (.kid .leaf
  .done)))), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 67], 149900000, 150100000)

theorem job81_ok : JobOk job81 := by decide +kernel

/-- Job 86. -/
def job86 : Job :=
  ((.split 150050000 .leaf .leaf), [1, 1, 2, 3, 4, 6, 9, 13, 20, 30, 45, 68, 102, 153, 229, 344,
  516, 774, 1163], 150000000, 150100000)

theorem job86_ok : JobOk job86 := by decide +kernel

end Kol.HM.Band
