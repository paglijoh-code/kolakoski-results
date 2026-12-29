import PpmNative

namespace Kol.Ppm
theorem a001 : search 26 25000 false 4096 2097152 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a001
end Kol.Ppm
