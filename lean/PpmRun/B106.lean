import PpmNative

namespace Kol.Ppm
theorem b106 : search 26 25000 true 4096 222298112 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b106
end Kol.Ppm
