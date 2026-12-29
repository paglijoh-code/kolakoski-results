import PpmNative

namespace Kol.Ppm
theorem b147 : search 26 25000 true 4096 308281344 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b147
end Kol.Ppm
