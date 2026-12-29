import PpmNative

namespace Kol.Ppm
theorem b120 : search 26 25000 true 4096 251658240 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b120
end Kol.Ppm
