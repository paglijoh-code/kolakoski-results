import PpmNative

namespace Kol.Ppm
theorem a241 : search 26 25000 false 4096 505413632 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a241
end Kol.Ppm
