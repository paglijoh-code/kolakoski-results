import PpmNative

namespace Kol.Ppm
theorem a188 : search 26 25000 false 4096 394264576 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a188
end Kol.Ppm
