import PpmNative

namespace Kol.Ppm
theorem b243 : search 26 25000 true 4096 509607936 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b243
end Kol.Ppm
