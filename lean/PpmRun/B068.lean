import PpmNative

namespace Kol.Ppm
theorem b068 : search 26 25000 true 4096 142606336 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b068
end Kol.Ppm
