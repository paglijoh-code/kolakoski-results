import OhNative

/-! one-height, §6: the runs for the heights 4 to 25, by compiled code. -/
namespace Kol.Oh
theorem run4 : test 3 1 2 3 = true := by native_decide
theorem run5 : test 4 1 4 3 = true := by native_decide
theorem run6 : test 5 3 11 3 = true := by native_decide
theorem run7 : test 6 1 5 5 = true := by native_decide
theorem run8 : test 7 3 19 47 = true := by native_decide
theorem run9 : test 8 3 31 117 = true := by native_decide
theorem run10 : test 9 2 19 155 = true := by native_decide
theorem run11 : test 10 1 11 277 = true := by native_decide
theorem run12 : test 11 5 83 603 = true := by native_decide
theorem run13 : test 12 1 17 1061 = true := by native_decide
theorem run14 : test 13 3 80 2053 = true := by native_decide
theorem run15 : test 14 1 31 4901 = true := by native_decide
theorem run16 : test 15 3 115 10117 = true := by native_decide
theorem run17 : test 16 2 97 18309 = true := by native_decide
theorem run18 : test 17 2 135 33225 = true := by native_decide
theorem run19 : test 18 3 206 68357 = true := by native_decide
theorem run20 : test 19 9 901 131341 = true := by native_decide
theorem run21 : test 20 27 2765 264069 = true := by native_decide
theorem run22 : test 21 7 964 534508 = true := by native_decide
theorem run23 : test 22 41 6343 1105295 = true := by native_decide
theorem run24 : test 23 41 8511 2136751 = true := by native_decide
theorem run25 : test 24 51 12673 4260415 = true := by native_decide
end Kol.Oh
#print axioms Kol.Oh.run25
