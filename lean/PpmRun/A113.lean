import PpmNative

namespace Kol.Ppm
theorem a113 : search 26 25000 false 4096 236978176 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a113
end Kol.Ppm
