import PpmNative

namespace Kol.Ppm
theorem b059 : search 26 25000 true 4096 123731968 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b059
end Kol.Ppm
