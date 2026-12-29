import PpmNative

namespace Kol.Ppm
theorem a167 : search 26 25000 false 4096 350224384 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a167
end Kol.Ppm
