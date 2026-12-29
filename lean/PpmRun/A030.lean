import PpmNative

namespace Kol.Ppm
theorem a030 : search 26 25000 false 4096 62914560 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a030
end Kol.Ppm
