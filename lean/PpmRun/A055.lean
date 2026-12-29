import PpmNative

namespace Kol.Ppm
theorem a055 : search 26 25000 false 4096 115343360 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a055
end Kol.Ppm
