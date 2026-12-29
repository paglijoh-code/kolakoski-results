import PpmNative

namespace Kol.Ppm
theorem b023 : search 26 25000 true 4096 48234496 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b023
end Kol.Ppm
