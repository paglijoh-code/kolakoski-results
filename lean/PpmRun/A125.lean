import PpmNative

namespace Kol.Ppm
theorem a125 : search 26 25000 false 4096 262144000 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a125
end Kol.Ppm
