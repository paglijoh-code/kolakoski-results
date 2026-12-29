import PpmNative

namespace Kol.Ppm
theorem b112 : search 26 25000 true 4096 234881024 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b112
end Kol.Ppm
