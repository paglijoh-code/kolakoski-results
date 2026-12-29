import PpmNative

namespace Kol.Ppm
theorem b194 : search 26 25000 true 4096 406847488 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b194
end Kol.Ppm
