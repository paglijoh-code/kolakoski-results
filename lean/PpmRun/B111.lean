import PpmNative

namespace Kol.Ppm
theorem b111 : search 26 25000 true 4096 232783872 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b111
end Kol.Ppm
