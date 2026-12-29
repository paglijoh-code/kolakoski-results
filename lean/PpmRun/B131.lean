import PpmNative

namespace Kol.Ppm
theorem b131 : search 26 25000 true 4096 274726912 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b131
end Kol.Ppm
