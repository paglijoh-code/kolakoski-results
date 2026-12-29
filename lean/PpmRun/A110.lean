import PpmNative

namespace Kol.Ppm
theorem a110 : search 26 25000 false 4096 230686720 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a110
end Kol.Ppm
