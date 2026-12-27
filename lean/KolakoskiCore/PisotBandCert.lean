/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.PisotBandJobs1
import KolakoskiCore.PisotBandJobs2
import KolakoskiCore.PisotBandJobs3
import KolakoskiCore.PisotBandJobs4
import KolakoskiCore.PisotBandJobs5
import KolakoskiCore.PisotBandJobs6

/-! # The `[HM]` band certificate

The skeleton of the certificate tree, with `ext` nodes pointing into the job list. -/

namespace Kol.HM.Band

/-- All jobs. -/
def jobs : List Job :=
  [job0, job1, job2, job3, job4, job5, job6, job7, job8, job9, job10, job11, job12, job13, job14,
  job15, job16, job17, job18, job19, job20, job21, job22, job23, job24, job25, job26, job27,
  job28, job29, job30, job31, job32, job33, job34, job35, job36, job37, job38, job39, job40,
  job41, job42, job43, job44, job45, job46, job47, job48, job49, job50, job51, job52, job53,
  job54, job55, job56, job57, job58, job59, job60, job61, job62, job63, job64, job65, job66,
  job67, job68, job69, job70, job71, job72, job73, job74, job75, job76, job77, job78, job79,
  job80, job81, job82, job83, job84, job85, job86, job87, job88, job89, job90, job91, job92,
  job93, job94, job95, job96, job97]

/-- The skeleton. -/
def skel : Cert :=
  (.branch (-1) (.kid .leaf (.kid (.ext 0) (.kid (.branch 0 (.kid .leaf (.kid (.branch 0 (.kid
  .leaf (.kid (.ext 1) (.kid (.branch 1 (.kid .leaf (.kid (.ext 2) (.kid (.branch 3 (.kid .leaf
  (.kid (.branch 5 (.kid .leaf (.kid (.branch 8 (.kid .leaf (.kid (.branch 12 (.kid .leaf (.kid
  (.branch 19 (.kid .leaf (.kid (.branch 29 (.kid .leaf (.kid (.branch 44 (.kid .leaf (.kid
  (.branch 66 (.kid .leaf (.kid (.branch 100 (.kid .leaf (.kid (.branch 150 (.kid .leaf (.kid
  (.branch 226 (.kid .leaf (.kid (.branch 339 (.kid .leaf (.kid (.split 150000000 (.branch 509
  (.kid .leaf (.kid (.branch 764 (.kid .leaf (.kid (.split 149950000 (.ext 3) (.branch 1146 (.kid
  .leaf (.kid (.branch 1719 (.kid .leaf (.kid (.split 149975000 (.branch 2579 (.kid (.branch 3867
  (.kid .leaf (.kid (.split 149962500 (.branch 5799 (.kid .leaf (.kid (.branch 8696 (.kid .leaf
  (.kid (.ext 4) (.kid (.ext 5) (.kid (.ext 6) .done))))) (.kid (.ext 7) .done)))) .leaf) (.kid
  (.ext 8) .done)))) (.kid (.ext 9) .done))) .leaf) (.kid (.ext 10) .done)))) (.kid (.ext 11)
  .done))))) (.kid (.ext 12) .done)))) (.kid .leaf .done)))) .leaf) (.kid (.ext 13) .done))))
  (.kid .leaf .done)))) (.kid (.branch 227 (.kid .leaf (.kid (.branch 341 (.kid .leaf (.kid
  (.branch 512 (.kid (.ext 14) (.kid (.ext 15) (.kid (.ext 16) .done)))) (.kid (.ext 17) .done))))
  .done))) .done)))) (.kid .leaf .done)))) (.kid (.branch 101 (.kid .leaf (.kid (.branch 152 (.kid
  .leaf (.kid (.branch 229 (.kid (.branch 343 (.kid .leaf (.kid (.branch 515 (.kid (.ext 18) (.kid
  (.split 150000000 (.ext 19) (.branch 773 (.kid .leaf (.kid (.branch 1160 (.kid .leaf (.kid (.ext
  20) (.kid (.ext 21) (.kid (.ext 22) .done))))) (.kid (.ext 23) .done))))) (.kid (.ext 24)
  .done)))) (.kid (.ext 25) .done)))) (.kid (.branch 344 (.kid (.ext 26) (.kid (.split 150000000
  .leaf (.branch 517 (.kid .leaf (.kid (.branch 776 (.kid .leaf (.kid (.split 150050000 .leaf
  (.branch 1165 (.kid .leaf (.kid (.ext 27) (.kid (.ext 28) .done))))) (.kid (.ext 29) .done))))
  .done)))) .done))) .done))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done)))))
  (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid (.branch 19 (.kid .leaf
  (.kid (.ext 30) (.kid (.branch 30 (.kid .leaf (.kid (.branch 46 (.kid .leaf (.kid (.branch 69
  (.kid .leaf (.kid (.branch 104 (.kid .leaf (.kid (.branch 156 (.kid .leaf (.kid (.ext 31) (.kid
  (.branch 236 (.kid .leaf (.kid (.branch 354 (.kid .leaf (.kid (.branch 532 (.kid (.split
  150000000 (.branch 797 (.kid .leaf (.kid (.branch 1195 (.kid .leaf (.kid (.split 149950000
  (.branch 1792 (.kid .leaf (.kid (.branch 2687 (.kid .leaf (.kid (.split 149925000 (.branch 4028
  (.kid .leaf (.kid (.ext 32) (.kid (.ext 33) (.kid (.ext 34) .done))))) .leaf) (.kid (.ext 35)
  (.kid (.ext 36) .done))))) (.kid (.ext 37) .done)))) .leaf) (.kid (.ext 38) (.kid (.ext 39)
  .done))))) (.kid (.ext 40) .done)))) .leaf) (.kid (.split 150000000 (.ext 41) (.ext 42)) (.kid
  (.ext 43) .done)))) (.kid (.branch 532 (.kid .leaf (.kid (.ext 44) (.kid (.split 150000000 (.ext
  45) (.branch 800 (.kid .leaf (.kid (.ext 46) (.kid (.split 150050000 .leaf (.ext 47)) .done)))))
  (.kid (.ext 48) .done))))) .done)))) (.kid .leaf .done)))) (.kid .leaf .done))))) (.kid .leaf
  .done)))) (.kid (.ext 49) .done)))) (.kid .leaf .done)))) (.kid (.ext 50) (.kid .leaf .done)))))
  (.kid .leaf .done))))) (.kid .leaf .done))))) (.kid (.ext 51) (.kid .leaf .done))))) (.kid (.ext
  52) (.kid .leaf .done))))) (.kid (.branch 6 (.kid .leaf (.kid (.branch 9 (.kid .leaf (.kid (.ext
  53) (.kid (.branch 15 (.kid .leaf (.kid (.branch 23 (.kid .leaf (.kid (.branch 35 (.kid .leaf
  (.kid (.branch 53 (.kid .leaf (.kid (.branch 80 (.kid .leaf (.kid (.branch 120 (.kid .leaf (.kid
  (.branch 181 (.kid .leaf (.kid (.branch 272 (.kid .leaf (.kid (.split 150000000 (.branch 408
  (.kid .leaf (.kid (.branch 613 (.kid (.branch 918 (.kid .leaf (.kid (.branch 1377 (.kid .leaf
  (.kid (.split 149950000 (.split 149925000 (.branch 2065 (.kid .leaf (.kid (.branch 3096 (.kid
  .leaf (.kid (.split 149912500 (.ext 54) (.ext 55)) (.kid (.ext 56) .done)))) .done))) .leaf)
  .leaf) (.kid (.ext 57) (.kid (.ext 58) .done))))) (.kid (.ext 59) (.kid (.ext 60) .done)))))
  (.kid (.ext 61) .done))) (.kid (.ext 62) .done)))) (.branch 409 (.kid .leaf (.kid (.branch 614
  (.kid .leaf (.kid (.branch 922 (.kid (.ext 63) (.kid (.split 150050000 (.branch 1383 (.kid .leaf
  (.kid (.ext 64) (.kid (.ext 65) .done)))) (.branch 1384 (.kid .leaf (.kid (.ext 66) (.kid (.ext
  67) .done))))) (.kid (.ext 68) .done)))) (.kid (.ext 69) .done)))) .done)))) (.kid .leaf
  .done)))) (.kid .leaf .done)))) (.kid (.branch 182 (.kid .leaf (.kid (.branch 273 (.kid .leaf
  (.kid (.branch 410 (.kid .leaf (.kid (.split 150000000 (.branch 615 (.kid .leaf (.kid (.branch
  923 (.kid .leaf (.kid (.split 149950000 (.branch 1384 (.kid .leaf (.kid (.ext 70) (.kid (.ext
  71) .done)))) .leaf) (.kid (.ext 72) .done)))) (.kid (.ext 73) .done)))) .leaf) (.kid (.ext 74)
  .done)))) (.kid (.branch 411 (.kid .leaf (.kid (.split 150000000 .leaf (.branch 618 (.kid
  (.branch 927 (.kid (.ext 75) (.kid (.ext 76) (.kid (.ext 77) .done)))) (.kid (.ext 78) .done))))
  (.kid (.ext 79) .done)))) (.kid .leaf .done))))) (.kid .leaf .done)))) (.kid .leaf .done)))))
  (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid
  .leaf .done)))) (.kid .leaf .done))))) (.kid .leaf .done)))) (.kid .leaf .done))))) (.kid .leaf
  .done))))) (.kid .leaf .done))))) (.kid (.branch 1 (.kid .leaf (.kid (.ext 80) (.kid (.branch 3
  (.kid .leaf (.kid (.branch 5 (.kid .leaf (.kid (.branch 8 (.kid .leaf (.kid (.branch 12 (.kid
  .leaf (.kid (.branch 19 (.kid .leaf (.kid (.branch 29 (.kid .leaf (.kid (.branch 44 (.kid .leaf
  (.kid (.branch 66 (.kid .leaf (.kid (.ext 81) (.kid (.branch 101 (.kid .leaf (.kid (.branch 152
  (.kid .leaf (.kid (.branch 229 (.kid (.branch 343 (.kid .leaf (.kid (.branch 515 (.kid (.ext 82)
  (.kid (.split 150000000 (.ext 83) (.branch 773 (.kid .leaf (.kid (.branch 1160 (.kid .leaf (.kid
  (.ext 84) (.kid (.ext 85) (.kid (.ext 86) .done))))) (.kid (.ext 87) .done))))) (.kid (.ext 88)
  .done)))) (.kid .leaf .done)))) (.kid (.branch 344 (.kid (.ext 89) (.kid (.split 150000000 .leaf
  (.branch 517 (.kid .leaf (.kid (.branch 776 (.kid .leaf (.kid (.split 150050000 .leaf (.branch
  1165 (.kid .leaf (.kid (.ext 90) (.kid (.ext 91) .done))))) (.kid (.ext 92) .done)))) .done))))
  .done))) .done))) .done))) .done))) (.kid .leaf .done))))) (.kid .leaf .done)))) (.kid .leaf
  .done)))) (.kid .leaf .done)))) (.kid (.branch 20 (.kid .leaf (.kid (.branch 30 (.kid .leaf
  (.kid (.branch 46 (.kid .leaf (.kid (.branch 69 (.kid .leaf (.kid (.branch 104 (.kid .leaf (.kid
  (.branch 157 (.kid .leaf (.kid (.branch 236 (.kid .leaf (.kid (.branch 354 (.kid .leaf (.kid
  (.ext 93) (.kid (.branch 532 (.kid .leaf (.kid (.ext 94) (.kid (.ext 95) (.kid (.ext 96)
  .done))))) .done)))) (.kid .leaf .done)))) .done))) (.kid .leaf .done)))) (.kid .leaf .done))))
  (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done)))) (.kid .leaf .done))))) (.kid
  .leaf .done)))) (.kid .leaf .done)))) (.kid (.ext 97) (.kid .leaf .done))))) (.kid .leaf
  .done))))) (.kid .leaf .done))))) (.kid .leaf .done)))))

theorem skel_ok : chk jobs skel [1] (stOf 149900000 [1]) 149900000 150100000 0 = true := by
  decide +kernel

theorem jobs_sound : ∀ j ∈ jobs, Sound j :=
  List.forall_iff_forall_mem.1 ⟨job0_ok.sound, job1_ok.sound, job2_ok.sound, job3_ok.sound,
  job4_ok.sound, job5_ok.sound, job6_ok.sound, job7_ok.sound, job8_ok.sound, job9_ok.sound,
  job10_ok.sound, job11_ok.sound, job12_ok.sound, job13_ok.sound, job14_ok.sound, job15_ok.sound,
  job16_ok.sound, job17_ok.sound, job18_ok.sound, job19_ok.sound, job20_ok.sound, job21_ok.sound,
  job22_ok.sound, job23_ok.sound, job24_ok.sound, job25_ok.sound, job26_ok.sound, job27_ok.sound,
  job28_ok.sound, job29_ok.sound, job30_ok.sound, job31_ok.sound, job32_ok.sound, job33_ok.sound,
  job34_ok.sound, job35_ok.sound, job36_ok.sound, job37_ok.sound, job38_ok.sound, job39_ok.sound,
  job40_ok.sound, job41_ok.sound, job42_ok.sound, job43_ok.sound, job44_ok.sound, job45_ok.sound,
  job46_ok.sound, job47_ok.sound, job48_ok.sound, job49_ok.sound, job50_ok.sound, job51_ok.sound,
  job52_ok.sound, job53_ok.sound, job54_ok.sound, job55_ok.sound, job56_ok.sound, job57_ok.sound,
  job58_ok.sound, job59_ok.sound, job60_ok.sound, job61_ok.sound, job62_ok.sound, job63_ok.sound,
  job64_ok.sound, job65_ok.sound, job66_ok.sound, job67_ok.sound, job68_ok.sound, job69_ok.sound,
  job70_ok.sound, job71_ok.sound, job72_ok.sound, job73_ok.sound, job74_ok.sound, job75_ok.sound,
  job76_ok.sound, job77_ok.sound, job78_ok.sound, job79_ok.sound, job80_ok.sound, job81_ok.sound,
  job82_ok.sound, job83_ok.sound, job84_ok.sound, job85_ok.sound, job86_ok.sound, job87_ok.sound,
  job88_ok.sound, job89_ok.sound, job90_ok.sound, job91_ok.sound, job92_ok.sound, job93_ok.sound,
  job94_ok.sound, job95_ok.sound, job96_ok.sound, job97_ok.sound⟩

end Kol.HM.Band
