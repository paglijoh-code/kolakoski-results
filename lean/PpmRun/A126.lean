import PpmNative

namespace Kol.Ppm
theorem a126 : search 26 25000 false 4096 264241152 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a126
end Kol.Ppm
