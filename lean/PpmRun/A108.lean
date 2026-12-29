import PpmNative

namespace Kol.Ppm
theorem a108 : search 26 25000 false 4096 226492416 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a108
end Kol.Ppm
