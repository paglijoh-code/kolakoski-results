import PpmNative

namespace Kol.Ppm
theorem b104 : search 26 25000 true 4096 218103808 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b104
end Kol.Ppm
