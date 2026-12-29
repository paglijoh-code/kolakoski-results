import PpmNative

namespace Kol.Ppm
theorem a170 : search 26 25000 false 4096 356515840 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a170
end Kol.Ppm
