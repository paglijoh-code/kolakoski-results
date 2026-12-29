import PpmNative

namespace Kol.Ppm
theorem a085 : search 26 25000 false 4096 178257920 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a085
end Kol.Ppm
