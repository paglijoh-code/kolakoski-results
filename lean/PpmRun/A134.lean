import PpmNative

namespace Kol.Ppm
theorem a134 : search 26 25000 false 4096 281018368 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a134
end Kol.Ppm
