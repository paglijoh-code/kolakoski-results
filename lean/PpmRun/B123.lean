import PpmNative

namespace Kol.Ppm
theorem b123 : search 26 25000 true 4096 257949696 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b123
end Kol.Ppm
