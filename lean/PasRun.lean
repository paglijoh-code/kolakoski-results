import PasProg
/-! The runs for `density/passage-complete`, Proposition 5: b, levels, p, q. -/
namespace Kol.Pas
theorem run_b2 : test 2 21 168 100000 = true := by native_decide
theorem run_b4 : test 4 20 82 100000 = true := by native_decide
theorem run_b6 : test 6 20 66 10000000 = true := by native_decide
theorem run_b8 : test 8 20 712 10000 = true := by native_decide
theorem run_b10 : test 10 20 130 1000000000 = true := by native_decide
theorem run_b12 : test 12 16 28 100000 = true := by native_decide
theorem run_b14 : test 14 16 24 10000000 = true := by native_decide
theorem run_b16 : test 16 16 49 1000 = true := by native_decide
theorem run_b18 : test 18 16 118 100000000 = true := by native_decide
theorem run_b20 : test 20 16 52 100000 = true := by native_decide
theorem run_b22 : test 22 20 36 1000000000 = true := by native_decide
theorem run_b24 : test 24 16 36 1000 = true := by native_decide
theorem run_b26 : test 26 16 80 1000000000 = true := by native_decide
theorem run_b28 : test 28 16 98 1000000 = true := by native_decide
theorem run_b30 : test 30 16 46 100000000 = true := by native_decide
theorem run_b32 : test 32 16 282 10000 = true := by native_decide
theorem run_b34 : test 34 16 66 1000000000 = true := by native_decide
theorem run_b36 : test 36 16 116 1000000 = true := by native_decide
theorem run_b38 : test 38 16 54 100000000 = true := by native_decide
theorem run_b40 : test 40 16 23 1000 = true := by native_decide
theorem run_b42 : test 42 16 110 10000000000 = true := by native_decide
theorem run_b44 : test 44 16 102 1000000 = true := by native_decide
theorem run_b46 : test 46 16 34 100000000 = true := by native_decide
end Kol.Pas
