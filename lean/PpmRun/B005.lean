import PpmNative

namespace Kol.Ppm
theorem b005 : search 26 25000 true 4096 10485760 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b005
end Kol.Ppm
