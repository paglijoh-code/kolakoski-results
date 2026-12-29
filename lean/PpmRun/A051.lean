import PpmNative

namespace Kol.Ppm
theorem a051 : search 26 25000 false 4096 106954752 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a051
end Kol.Ppm
