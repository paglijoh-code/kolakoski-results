import PpmNative

namespace Kol.Ppm
theorem b225 : search 26 25000 true 4096 471859200 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b225
end Kol.Ppm
