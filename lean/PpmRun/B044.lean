import PpmNative

namespace Kol.Ppm
theorem b044 : search 26 25000 true 4096 92274688 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b044
end Kol.Ppm
