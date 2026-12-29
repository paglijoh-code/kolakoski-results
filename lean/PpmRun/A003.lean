import PpmNative

namespace Kol.Ppm
theorem a003 : search 26 25000 false 4096 6291456 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a003
end Kol.Ppm
