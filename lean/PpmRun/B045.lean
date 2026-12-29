import PpmNative

namespace Kol.Ppm
theorem b045 : search 26 25000 true 4096 94371840 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b045
end Kol.Ppm
