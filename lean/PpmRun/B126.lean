import PpmNative

namespace Kol.Ppm
theorem b126 : search 26 25000 true 4096 264241152 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b126
end Kol.Ppm
