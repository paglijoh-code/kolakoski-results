import PpmNative

namespace Kol.Ppm
theorem a088 : search 26 25000 false 4096 184549376 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a088
end Kol.Ppm
