import PpmNative

namespace Kol.Ppm
theorem a150 : search 26 25000 false 4096 314572800 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a150
end Kol.Ppm
