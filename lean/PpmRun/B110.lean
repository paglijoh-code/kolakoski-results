import PpmNative

namespace Kol.Ppm
theorem b110 : search 26 25000 true 4096 230686720 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b110
end Kol.Ppm
