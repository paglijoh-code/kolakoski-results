import PpmNative

namespace Kol.Ppm
theorem b010 : search 26 25000 true 4096 20971520 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b010
end Kol.Ppm
