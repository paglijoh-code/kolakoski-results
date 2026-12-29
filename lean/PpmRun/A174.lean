import PpmNative

namespace Kol.Ppm
theorem a174 : search 26 25000 false 4096 364904448 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a174
end Kol.Ppm
