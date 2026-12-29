import PpmNative

namespace Kol.Ppm
theorem b079 : search 26 25000 true 4096 165675008 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b079
end Kol.Ppm
