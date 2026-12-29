import PpmNative

namespace Kol.Ppm
theorem b011 : search 26 25000 true 4096 23068672 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b011
end Kol.Ppm
