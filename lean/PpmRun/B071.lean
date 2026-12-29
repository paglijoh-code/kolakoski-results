import PpmNative

namespace Kol.Ppm
theorem b071 : search 26 25000 true 4096 148897792 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b071
end Kol.Ppm
