import PpmNative

namespace Kol.Ppm
theorem b254 : search 26 25000 true 4096 532676608 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b254
end Kol.Ppm
