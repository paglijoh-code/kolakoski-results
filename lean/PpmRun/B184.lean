import PpmNative

namespace Kol.Ppm
theorem b184 : search 26 25000 true 4096 385875968 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b184
end Kol.Ppm
