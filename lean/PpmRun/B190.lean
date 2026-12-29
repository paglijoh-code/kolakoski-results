import PpmNative

namespace Kol.Ppm
theorem b190 : search 26 25000 true 4096 398458880 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b190
end Kol.Ppm
