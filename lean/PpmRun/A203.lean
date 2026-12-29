import PpmNative

namespace Kol.Ppm
theorem a203 : search 26 25000 false 4096 425721856 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a203
end Kol.Ppm
