import PpmNative

namespace Kol.Ppm
theorem b130 : search 26 25000 true 4096 272629760 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b130
end Kol.Ppm
