import PpmNative

namespace Kol.Ppm
theorem a066 : search 26 25000 false 4096 138412032 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a066
end Kol.Ppm
