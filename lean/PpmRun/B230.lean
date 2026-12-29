import PpmNative

namespace Kol.Ppm
theorem b230 : search 26 25000 true 4096 482344960 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b230
end Kol.Ppm
