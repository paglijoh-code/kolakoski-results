import PpmNative

namespace Kol.Ppm
theorem a084 : search 26 25000 false 4096 176160768 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a084
end Kol.Ppm
