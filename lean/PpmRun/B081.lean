import PpmNative

namespace Kol.Ppm
theorem b081 : search 26 25000 true 4096 169869312 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b081
end Kol.Ppm
