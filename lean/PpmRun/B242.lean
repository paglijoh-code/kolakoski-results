import PpmNative

namespace Kol.Ppm
theorem b242 : search 26 25000 true 4096 507510784 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b242
end Kol.Ppm
