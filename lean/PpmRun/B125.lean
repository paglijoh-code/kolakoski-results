import PpmNative

namespace Kol.Ppm
theorem b125 : search 26 25000 true 4096 262144000 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b125
end Kol.Ppm
