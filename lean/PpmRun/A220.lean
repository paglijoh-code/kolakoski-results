import PpmNative

namespace Kol.Ppm
theorem a220 : search 26 25000 false 4096 461373440 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a220
end Kol.Ppm
