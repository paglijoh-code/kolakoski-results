import PpmNative

namespace Kol.Ppm
theorem b149 : search 26 25000 true 4096 312475648 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b149
end Kol.Ppm
