import PpmNative

namespace Kol.Ppm
theorem b223 : search 26 25000 true 4096 467664896 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b223
end Kol.Ppm
