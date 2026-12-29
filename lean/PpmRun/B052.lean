import PpmNative

namespace Kol.Ppm
theorem b052 : search 26 25000 true 4096 109051904 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b052
end Kol.Ppm
