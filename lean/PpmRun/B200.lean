import PpmNative

namespace Kol.Ppm
theorem b200 : search 26 25000 true 4096 419430400 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b200
end Kol.Ppm
