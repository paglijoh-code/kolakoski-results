import PpmNative

namespace Kol.Ppm
theorem b058 : search 26 25000 true 4096 121634816 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b058
end Kol.Ppm
