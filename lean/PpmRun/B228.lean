import PpmNative

namespace Kol.Ppm
theorem b228 : search 26 25000 true 4096 478150656 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b228
end Kol.Ppm
