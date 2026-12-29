import PpmNative

namespace Kol.Ppm
theorem b196 : search 26 25000 true 4096 411041792 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b196
end Kol.Ppm
