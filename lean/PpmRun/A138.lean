import PpmNative

namespace Kol.Ppm
theorem a138 : search 26 25000 false 4096 289406976 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a138
end Kol.Ppm
