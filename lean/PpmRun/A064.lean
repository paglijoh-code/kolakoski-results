import PpmNative

namespace Kol.Ppm
theorem a064 : search 26 25000 false 4096 134217728 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a064
end Kol.Ppm
