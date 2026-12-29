import PpmNative

namespace Kol.Ppm
theorem a229 : search 26 25000 false 4096 480247808 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a229
end Kol.Ppm
