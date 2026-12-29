import PpmNative

namespace Kol.Ppm
theorem a231 : search 26 25000 false 4096 484442112 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a231
end Kol.Ppm
