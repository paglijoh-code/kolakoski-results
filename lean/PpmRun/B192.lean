import PpmNative

namespace Kol.Ppm
theorem b192 : search 26 25000 true 4096 402653184 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b192
end Kol.Ppm
