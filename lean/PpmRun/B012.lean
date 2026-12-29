import PpmNative

namespace Kol.Ppm
theorem b012 : search 26 25000 true 4096 25165824 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b012
end Kol.Ppm
