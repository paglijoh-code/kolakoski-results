import PpmNative

namespace Kol.Ppm
theorem b077 : search 26 25000 true 4096 161480704 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b077
end Kol.Ppm
