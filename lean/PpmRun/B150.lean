import PpmNative

namespace Kol.Ppm
theorem b150 : search 26 25000 true 4096 314572800 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b150
end Kol.Ppm
