import PpmNative

namespace Kol.Ppm
theorem a130 : search 26 25000 false 4096 272629760 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a130
end Kol.Ppm
