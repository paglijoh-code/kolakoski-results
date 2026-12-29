import PpmNative

namespace Kol.Ppm
theorem b082 : search 26 25000 true 4096 171966464 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b082
end Kol.Ppm
