import PpmNative

namespace Kol.Ppm
theorem a011 : search 26 25000 false 4096 23068672 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a011
end Kol.Ppm
