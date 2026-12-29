import PpmNative

namespace Kol.Ppm
theorem a160 : search 26 25000 false 4096 335544320 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a160
end Kol.Ppm
