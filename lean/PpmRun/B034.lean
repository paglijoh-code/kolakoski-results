import PpmNative

namespace Kol.Ppm
theorem b034 : search 26 25000 true 4096 71303168 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b034
end Kol.Ppm
