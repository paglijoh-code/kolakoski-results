import FxProg

/-! structure/fixed-columns, Theorem E: the large cases, run by compiled code. -/
namespace Kol.Fxp
theorem run_c : testC = true := by native_decide
theorem all_eight : ((ws 8).all fun w => !go 13 w) = true := by native_decide
theorem sm_ten : ((sl 10).all fun w => !go 18 w) = true := by native_decide
theorem sm_fourteen : ((sl 14).all fun w => !go 17 w) = true := by native_decide
end Kol.Fxp
#print axioms Kol.Fxp.run_c
