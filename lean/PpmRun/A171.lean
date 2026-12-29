import PpmNative

namespace Kol.Ppm
theorem a171 : search 26 25000 false 4096 358612992 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a171
end Kol.Ppm
