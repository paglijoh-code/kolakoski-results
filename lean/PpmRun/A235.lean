import PpmNative

namespace Kol.Ppm
theorem a235 : search 26 25000 false 4096 492830720 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a235
end Kol.Ppm
