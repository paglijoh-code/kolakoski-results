import PpmNative

namespace Kol.Ppm
theorem a047 : search 26 25000 false 4096 98566144 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a047
end Kol.Ppm
