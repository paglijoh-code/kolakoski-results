import PpmNative

namespace Kol.Ppm
theorem b065 : search 26 25000 true 4096 136314880 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b065
end Kol.Ppm
