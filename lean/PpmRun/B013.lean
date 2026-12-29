import PpmNative

namespace Kol.Ppm
theorem b013 : search 26 25000 true 4096 27262976 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b013
end Kol.Ppm
