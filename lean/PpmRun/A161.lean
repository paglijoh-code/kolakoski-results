import PpmNative

namespace Kol.Ppm
theorem a161 : search 26 25000 false 4096 337641472 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a161
end Kol.Ppm
