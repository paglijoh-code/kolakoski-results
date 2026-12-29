import PpmNative

namespace Kol.Ppm
theorem a222 : search 26 25000 false 4096 465567744 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a222
end Kol.Ppm
