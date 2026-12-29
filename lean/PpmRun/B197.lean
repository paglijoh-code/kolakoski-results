import PpmNative

namespace Kol.Ppm
theorem b197 : search 26 25000 true 4096 413138944 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b197
end Kol.Ppm
