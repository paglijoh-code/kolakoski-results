import PpmNative

namespace Kol.Ppm
theorem b237 : search 26 25000 true 4096 497025024 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b237
end Kol.Ppm
