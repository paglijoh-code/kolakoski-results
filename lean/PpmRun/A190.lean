import PpmNative

namespace Kol.Ppm
theorem a190 : search 26 25000 false 4096 398458880 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a190
end Kol.Ppm
