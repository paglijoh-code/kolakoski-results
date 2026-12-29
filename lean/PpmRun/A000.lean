import PpmNative

namespace Kol.Ppm
theorem a000 : search 26 25000 false 4096 0 2 1048576 ≠ 0 := of_part (by native_decide)
#print axioms a000
end Kol.Ppm
