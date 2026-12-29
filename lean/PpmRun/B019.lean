import PpmNative

namespace Kol.Ppm
theorem b019 : search 26 25000 true 4096 39845888 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b019
end Kol.Ppm
