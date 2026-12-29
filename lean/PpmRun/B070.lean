import PpmNative

namespace Kol.Ppm
theorem b070 : search 26 25000 true 4096 146800640 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b070
end Kol.Ppm
