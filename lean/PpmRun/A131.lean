import PpmNative

namespace Kol.Ppm
theorem a131 : search 26 25000 false 4096 274726912 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a131
end Kol.Ppm
