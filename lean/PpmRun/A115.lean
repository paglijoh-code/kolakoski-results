import PpmNative

namespace Kol.Ppm
theorem a115 : search 26 25000 false 4096 241172480 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a115
end Kol.Ppm
