import PpmNative

namespace Kol.Ppm
theorem a124 : search 26 25000 false 4096 260046848 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a124
end Kol.Ppm
