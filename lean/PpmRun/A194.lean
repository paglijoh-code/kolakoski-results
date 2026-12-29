import PpmNative

namespace Kol.Ppm
theorem a194 : search 26 25000 false 4096 406847488 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a194
end Kol.Ppm
