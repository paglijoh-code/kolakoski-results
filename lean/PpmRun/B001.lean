import PpmNative

namespace Kol.Ppm
theorem b001 : search 26 25000 true 4096 2097152 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b001
end Kol.Ppm
