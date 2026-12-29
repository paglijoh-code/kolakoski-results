import PpmNative

namespace Kol.Ppm
theorem b177 : search 26 25000 true 4096 371195904 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b177
end Kol.Ppm
