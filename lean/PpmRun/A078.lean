import PpmNative

namespace Kol.Ppm
theorem a078 : search 26 25000 false 4096 163577856 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a078
end Kol.Ppm
