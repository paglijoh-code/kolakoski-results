import PpmNative

namespace Kol.Ppm
theorem a237 : search 26 25000 false 4096 497025024 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a237
end Kol.Ppm
