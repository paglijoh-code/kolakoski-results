import OneNative

/-! one-defect: the search, run by compiled code. -/
namespace Kol.One
theorem run6 : part 6 6 = true := by native_decide
theorem run12 : part 12 1 = true := by native_decide
theorem run14 : part 14 7 = true := by native_decide
theorem run21 : part 21 20 = true := by native_decide
theorem run41 : part 41 442 = true := by native_decide
end Kol.One
#print axioms Kol.One.run6
#print axioms Kol.One.run12
#print axioms Kol.One.run14
#print axioms Kol.One.run21
#print axioms Kol.One.run41
