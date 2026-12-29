import PpmNative

namespace Kol.Ppm
theorem b096 : search 26 25000 true 4096 201326592 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b096
end Kol.Ppm
