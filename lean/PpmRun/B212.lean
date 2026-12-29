import PpmNative

namespace Kol.Ppm
theorem b212 : search 26 25000 true 4096 444596224 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b212
end Kol.Ppm
