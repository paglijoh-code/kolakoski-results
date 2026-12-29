import PpmNative

namespace Kol.Ppm
theorem a184 : search 26 25000 false 4096 385875968 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a184
end Kol.Ppm
