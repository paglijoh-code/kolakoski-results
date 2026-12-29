import PpmNative

namespace Kol.Ppm
theorem b087 : search 26 25000 true 4096 182452224 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b087
end Kol.Ppm
