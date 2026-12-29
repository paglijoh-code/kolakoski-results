import PpmNative

namespace Kol.Ppm
theorem b226 : search 26 25000 true 4096 473956352 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b226
end Kol.Ppm
