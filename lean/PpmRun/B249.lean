import PpmNative

namespace Kol.Ppm
theorem b249 : search 26 25000 true 4096 522190848 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b249
end Kol.Ppm
