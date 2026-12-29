import PpmNative

namespace Kol.Ppm
theorem a069 : search 26 25000 false 4096 144703488 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a069
end Kol.Ppm
