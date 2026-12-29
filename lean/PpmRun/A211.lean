import PpmNative

namespace Kol.Ppm
theorem a211 : search 26 25000 false 4096 442499072 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a211
end Kol.Ppm
