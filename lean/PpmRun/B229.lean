import PpmNative

namespace Kol.Ppm
theorem b229 : search 26 25000 true 4096 480247808 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b229
end Kol.Ppm
