import EfProg

/-! early-forks, §8: the second table, run by compiled code. -/
namespace Kol.Efn
theorem run_big : testBig 1240000 = true := by native_decide
theorem run_small : testSmall 20000 698 (some 549) = true := by native_decide
theorem run_long : testSmall 180000 2098 none = true := by native_decide
theorem run_D : testD 70000 = true := by native_decide
end Kol.Efn
#print axioms Kol.Efn.run_big
