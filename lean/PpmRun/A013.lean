import PpmNative

namespace Kol.Ppm
theorem a013 : search 26 25000 false 4096 27262976 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a013
end Kol.Ppm
