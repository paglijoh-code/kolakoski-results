import PpmNative

namespace Kol.Ppm
theorem a156 : search 26 25000 false 4096 327155712 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a156
end Kol.Ppm
