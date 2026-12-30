import FxProg

/-! structure/fixed-columns, the small cases of Theorem E and its table, checked by the Lean kernel. -/
namespace Kol.Fxp

theorem all_two : ((ws 2).all fun w => !go 4 w) = true := by decide +kernel
theorem all_four : ((ws 4).all fun w => !go 7 w) = true := by decide +kernel
theorem all_six : ((ws 6).all fun w => !go 5 w) = true := by decide +kernel
theorem sm_two : ((sl 2).all fun w => !go 4 w) = true := by decide +kernel
theorem sm_four : ((sl 4).all fun w => !go 6 w) = true := by decide +kernel
theorem sm_six : ((sl 6).all fun w => !go 5 w) = true := by decide +kernel
theorem sm_eight : ((sl 8).all fun w => !go 8 w) = true := by decide +kernel
theorem sm_twelve : ((sl 12).all fun w => !go 7 w) = true := by decide +kernel
end Kol.Fxp
#print axioms Kol.Fxp.sm_twelve
