import PpmNative

namespace Kol.Ppm
theorem a089 : search 26 25000 false 4096 186646528 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a089
end Kol.Ppm
