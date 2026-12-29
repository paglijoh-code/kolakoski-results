import PpmNative

namespace Kol.Ppm
theorem b089 : search 26 25000 true 4096 186646528 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b089
end Kol.Ppm
