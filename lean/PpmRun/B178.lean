import PpmNative

namespace Kol.Ppm
theorem b178 : search 26 25000 true 4096 373293056 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b178
end Kol.Ppm
