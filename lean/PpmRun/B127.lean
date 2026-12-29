import PpmNative

namespace Kol.Ppm
theorem b127 : search 26 25000 true 4096 266338304 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b127
end Kol.Ppm
