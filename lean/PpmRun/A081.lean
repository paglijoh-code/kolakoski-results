import PpmNative

namespace Kol.Ppm
theorem a081 : search 26 25000 false 4096 169869312 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a081
end Kol.Ppm
