import PpmNative

namespace Kol.Ppm
theorem b233 : search 26 25000 true 4096 488636416 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b233
end Kol.Ppm
