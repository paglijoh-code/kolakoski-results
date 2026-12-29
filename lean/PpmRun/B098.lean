import PpmNative

namespace Kol.Ppm
theorem b098 : search 26 25000 true 4096 205520896 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b098
end Kol.Ppm
