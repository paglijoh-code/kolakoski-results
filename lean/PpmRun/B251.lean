import PpmNative

namespace Kol.Ppm
theorem b251 : search 26 25000 true 4096 526385152 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b251
end Kol.Ppm
