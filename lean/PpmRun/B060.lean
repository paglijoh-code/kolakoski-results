import PpmNative

namespace Kol.Ppm
theorem b060 : search 26 25000 true 4096 125829120 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b060
end Kol.Ppm
