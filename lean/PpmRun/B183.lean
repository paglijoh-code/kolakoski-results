import PpmNative

namespace Kol.Ppm
theorem b183 : search 26 25000 true 4096 383778816 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b183
end Kol.Ppm
