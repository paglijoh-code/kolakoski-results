import PpmNative

namespace Kol.Ppm
theorem b026 : search 26 25000 true 4096 54525952 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b026
end Kol.Ppm
