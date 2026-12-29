import PpmNative

namespace Kol.Ppm
theorem b118 : search 26 25000 true 4096 247463936 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b118
end Kol.Ppm
