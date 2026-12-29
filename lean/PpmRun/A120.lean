import PpmNative

namespace Kol.Ppm
theorem a120 : search 26 25000 false 4096 251658240 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a120
end Kol.Ppm
