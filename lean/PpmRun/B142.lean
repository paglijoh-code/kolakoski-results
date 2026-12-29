import PpmNative

namespace Kol.Ppm
theorem b142 : search 26 25000 true 4096 297795584 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b142
end Kol.Ppm
