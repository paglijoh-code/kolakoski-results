import PpmNative

namespace Kol.Ppm
theorem b014 : search 26 25000 true 4096 29360128 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b014
end Kol.Ppm
