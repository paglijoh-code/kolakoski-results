import PpmNative

namespace Kol.Ppm
theorem b039 : search 26 25000 true 4096 81788928 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b039
end Kol.Ppm
