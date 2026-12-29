import PpmNative

namespace Kol.Ppm
theorem a026 : search 26 25000 false 4096 54525952 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a026
end Kol.Ppm
