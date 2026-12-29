import PpmNative

namespace Kol.Ppm
theorem b215 : search 26 25000 true 4096 450887680 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b215
end Kol.Ppm
