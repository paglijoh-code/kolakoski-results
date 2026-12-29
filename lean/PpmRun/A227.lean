import PpmNative

namespace Kol.Ppm
theorem a227 : search 26 25000 false 4096 476053504 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a227
end Kol.Ppm
