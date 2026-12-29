import PpmNative

namespace Kol.Ppm
theorem a169 : search 26 25000 false 4096 354418688 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a169
end Kol.Ppm
