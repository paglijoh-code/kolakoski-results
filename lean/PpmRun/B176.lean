import PpmNative

namespace Kol.Ppm
theorem b176 : search 26 25000 true 4096 369098752 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b176
end Kol.Ppm
