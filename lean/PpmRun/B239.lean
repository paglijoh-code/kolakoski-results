import PpmNative

namespace Kol.Ppm
theorem b239 : search 26 25000 true 4096 501219328 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b239
end Kol.Ppm
