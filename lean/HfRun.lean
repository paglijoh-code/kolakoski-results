import HfProg
/-! The two runs of the search for `structure/height-four-cost`: 18 levels, bound 7/1000. -/
namespace Kol.Hf
theorem run_q : test false 17 7 = true := by native_decide
theorem run_b : test true 17 7 = true := by native_decide
end Kol.Hf
