import DensityNative
/-! Small end-to-end runs of the search program, against the published `expected/small_*.txt`. -/
namespace Kol.DS
theorem small24p : search 24 12 2500 false 2048 0 256 65536 = 35773116 := by native_decide
theorem small24m : search 24 12 2500 true 2048 0 256 65536 = 34121739 := by native_decide
end Kol.DS
