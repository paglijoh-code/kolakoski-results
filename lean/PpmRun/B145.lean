import PpmNative

namespace Kol.Ppm
theorem b145 : search 26 25000 true 4096 304087040 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b145
end Kol.Ppm
