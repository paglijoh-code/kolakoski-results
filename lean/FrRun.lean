import FrNative

/-! first-repeats, §7: the table, run by compiled code. -/
namespace Kol.Frn
theorem run : test = true := by native_decide
end Kol.Frn
#print axioms Kol.Frn.run
