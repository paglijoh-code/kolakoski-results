import PpmNative

namespace Kol.Ppm
theorem b219 : search 26 25000 true 4096 459276288 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b219
end Kol.Ppm
