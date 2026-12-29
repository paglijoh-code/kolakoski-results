import PpmNative

namespace Kol.Ppm
theorem a197 : search 26 25000 false 4096 413138944 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a197
end Kol.Ppm
