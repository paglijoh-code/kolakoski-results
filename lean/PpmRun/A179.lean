import PpmNative

namespace Kol.Ppm
theorem a179 : search 26 25000 false 4096 375390208 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a179
end Kol.Ppm
