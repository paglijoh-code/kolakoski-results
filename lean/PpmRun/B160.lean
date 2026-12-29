import PpmNative

namespace Kol.Ppm
theorem b160 : search 26 25000 true 4096 335544320 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b160
end Kol.Ppm
