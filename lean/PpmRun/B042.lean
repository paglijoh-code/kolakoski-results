import PpmNative

namespace Kol.Ppm
theorem b042 : search 26 25000 true 4096 88080384 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b042
end Kol.Ppm
