import PpmNative

namespace Kol.Ppm
theorem b198 : search 26 25000 true 4096 415236096 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b198
end Kol.Ppm
