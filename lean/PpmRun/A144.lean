import PpmNative

namespace Kol.Ppm
theorem a144 : search 26 25000 false 4096 301989888 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a144
end Kol.Ppm
