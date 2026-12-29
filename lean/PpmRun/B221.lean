import PpmNative

namespace Kol.Ppm
theorem b221 : search 26 25000 true 4096 463470592 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b221
end Kol.Ppm
