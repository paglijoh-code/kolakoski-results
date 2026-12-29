import PpmNative

namespace Kol.Ppm
theorem a154 : search 26 25000 false 4096 322961408 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a154
end Kol.Ppm
