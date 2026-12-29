import PpmNative

namespace Kol.Ppm
theorem b030 : search 26 25000 true 4096 62914560 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b030
end Kol.Ppm
