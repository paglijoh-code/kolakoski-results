import PpmNative

namespace Kol.Ppm
theorem b174 : search 26 25000 true 4096 364904448 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b174
end Kol.Ppm
