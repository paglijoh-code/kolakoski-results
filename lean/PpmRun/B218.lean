import PpmNative

namespace Kol.Ppm
theorem b218 : search 26 25000 true 4096 457179136 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b218
end Kol.Ppm
