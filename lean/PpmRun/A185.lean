import PpmNative

namespace Kol.Ppm
theorem a185 : search 26 25000 false 4096 387973120 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a185
end Kol.Ppm
