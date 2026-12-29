import PpmNative

namespace Kol.Ppm
theorem b025 : search 26 25000 true 4096 52428800 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b025
end Kol.Ppm
