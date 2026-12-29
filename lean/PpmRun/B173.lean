import PpmNative

namespace Kol.Ppm
theorem b173 : search 26 25000 true 4096 362807296 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b173
end Kol.Ppm
