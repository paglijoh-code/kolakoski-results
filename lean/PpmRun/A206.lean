import PpmNative

namespace Kol.Ppm
theorem a206 : search 26 25000 false 4096 432013312 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a206
end Kol.Ppm
