import PpmNative

namespace Kol.Ppm
theorem a002 : search 26 25000 false 4096 4194304 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a002
end Kol.Ppm
