import PpmNative

namespace Kol.Ppm
theorem b191 : search 26 25000 true 4096 400556032 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b191
end Kol.Ppm
