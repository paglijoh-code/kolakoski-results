import PpmNative

namespace Kol.Ppm
theorem b181 : search 26 25000 true 4096 379584512 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b181
end Kol.Ppm
