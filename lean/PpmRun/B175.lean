import PpmNative

namespace Kol.Ppm
theorem b175 : search 26 25000 true 4096 367001600 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b175
end Kol.Ppm
