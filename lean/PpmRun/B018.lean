import PpmNative

namespace Kol.Ppm
theorem b018 : search 26 25000 true 4096 37748736 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b018
end Kol.Ppm
