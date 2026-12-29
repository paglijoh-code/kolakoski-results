import PpmNative

namespace Kol.Ppm
theorem a200 : search 26 25000 false 4096 419430400 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a200
end Kol.Ppm
