import PpmNative

namespace Kol.Ppm
theorem a186 : search 26 25000 false 4096 390070272 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a186
end Kol.Ppm
