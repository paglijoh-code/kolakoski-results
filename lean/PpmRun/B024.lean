import PpmNative

namespace Kol.Ppm
theorem b024 : search 26 25000 true 4096 50331648 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b024
end Kol.Ppm
