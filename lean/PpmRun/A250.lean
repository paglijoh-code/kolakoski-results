import PpmNative

namespace Kol.Ppm
theorem a250 : search 26 25000 false 4096 524288000 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a250
end Kol.Ppm
