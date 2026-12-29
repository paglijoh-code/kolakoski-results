import PpmNative

namespace Kol.Ppm
theorem a031 : search 26 25000 false 4096 65011712 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a031
end Kol.Ppm
