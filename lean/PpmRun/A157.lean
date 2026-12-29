import PpmNative

namespace Kol.Ppm
theorem a157 : search 26 25000 false 4096 329252864 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a157
end Kol.Ppm
