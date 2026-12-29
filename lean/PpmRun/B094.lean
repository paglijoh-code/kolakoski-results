import PpmNative

namespace Kol.Ppm
theorem b094 : search 26 25000 true 4096 197132288 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b094
end Kol.Ppm
