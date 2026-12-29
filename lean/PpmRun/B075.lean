import PpmNative

namespace Kol.Ppm
theorem b075 : search 26 25000 true 4096 157286400 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b075
end Kol.Ppm
