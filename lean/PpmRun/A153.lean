import PpmNative

namespace Kol.Ppm
theorem a153 : search 26 25000 false 4096 320864256 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a153
end Kol.Ppm
