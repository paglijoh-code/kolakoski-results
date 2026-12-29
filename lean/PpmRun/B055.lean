import PpmNative

namespace Kol.Ppm
theorem b055 : search 26 25000 true 4096 115343360 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b055
end Kol.Ppm
