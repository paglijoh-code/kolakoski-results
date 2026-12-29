import PpmNative

namespace Kol.Ppm
theorem b193 : search 26 25000 true 4096 404750336 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b193
end Kol.Ppm
