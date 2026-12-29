import PpmNative

namespace Kol.Ppm
theorem a139 : search 26 25000 false 4096 291504128 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a139
end Kol.Ppm
