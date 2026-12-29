import PpmNative

namespace Kol.Ppm
theorem b240 : search 26 25000 true 4096 503316480 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b240
end Kol.Ppm
