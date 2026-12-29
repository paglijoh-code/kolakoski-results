import PpmNative

namespace Kol.Ppm
theorem b041 : search 26 25000 true 4096 85983232 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b041
end Kol.Ppm
