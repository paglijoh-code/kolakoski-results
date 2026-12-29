import PpmNative

namespace Kol.Ppm
theorem b166 : search 26 25000 true 4096 348127232 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b166
end Kol.Ppm
