import PpmNative

namespace Kol.Ppm
theorem b003 : search 26 25000 true 4096 6291456 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b003
end Kol.Ppm
