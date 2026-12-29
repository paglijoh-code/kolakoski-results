import PpmNative

namespace Kol.Ppm
theorem b035 : search 26 25000 true 4096 73400320 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b035
end Kol.Ppm
