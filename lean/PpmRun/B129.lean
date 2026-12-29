import PpmNative

namespace Kol.Ppm
theorem b129 : search 26 25000 true 4096 270532608 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b129
end Kol.Ppm
