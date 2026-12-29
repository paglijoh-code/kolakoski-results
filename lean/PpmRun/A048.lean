import PpmNative

namespace Kol.Ppm
theorem a048 : search 26 25000 false 4096 100663296 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a048
end Kol.Ppm
