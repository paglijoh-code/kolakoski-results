import PpmNative

namespace Kol.Ppm
theorem a023 : search 26 25000 false 4096 48234496 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a023
end Kol.Ppm
