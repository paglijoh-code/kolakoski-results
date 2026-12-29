import PpmNative

namespace Kol.Ppm
theorem b203 : search 26 25000 true 4096 425721856 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b203
end Kol.Ppm
