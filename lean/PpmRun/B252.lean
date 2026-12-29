import PpmNative

namespace Kol.Ppm
theorem b252 : search 26 25000 true 4096 528482304 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b252
end Kol.Ppm
