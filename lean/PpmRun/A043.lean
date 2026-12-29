import PpmNative

namespace Kol.Ppm
theorem a043 : search 26 25000 false 4096 90177536 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a043
end Kol.Ppm
