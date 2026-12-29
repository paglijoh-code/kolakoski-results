import PpmNative

namespace Kol.Ppm
theorem b234 : search 26 25000 true 4096 490733568 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b234
end Kol.Ppm
