import PpmNative

namespace Kol.Ppm
theorem b143 : search 26 25000 true 4096 299892736 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b143
end Kol.Ppm
