import PpmNative

namespace Kol.Ppm
theorem b214 : search 26 25000 true 4096 448790528 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b214
end Kol.Ppm
