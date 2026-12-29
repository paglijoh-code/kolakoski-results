import PpmNative

namespace Kol.Ppm
theorem b216 : search 26 25000 true 4096 452984832 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b216
end Kol.Ppm
