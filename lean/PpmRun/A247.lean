import PpmNative

namespace Kol.Ppm
theorem a247 : search 26 25000 false 4096 517996544 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a247
end Kol.Ppm
