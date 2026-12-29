import PpmNative

namespace Kol.Ppm
theorem b100 : search 26 25000 true 4096 209715200 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b100
end Kol.Ppm
