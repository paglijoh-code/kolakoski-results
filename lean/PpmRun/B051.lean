import PpmNative

namespace Kol.Ppm
theorem b051 : search 26 25000 true 4096 106954752 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b051
end Kol.Ppm
