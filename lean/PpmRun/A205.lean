import PpmNative

namespace Kol.Ppm
theorem a205 : search 26 25000 false 4096 429916160 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a205
end Kol.Ppm
