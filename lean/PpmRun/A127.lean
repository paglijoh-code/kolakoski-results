import PpmNative

namespace Kol.Ppm
theorem a127 : search 26 25000 false 4096 266338304 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a127
end Kol.Ppm
