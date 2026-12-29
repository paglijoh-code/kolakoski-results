import PpmNative

namespace Kol.Ppm
theorem b132 : search 26 25000 true 4096 276824064 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b132
end Kol.Ppm
