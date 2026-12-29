import PpmNative

namespace Kol.Ppm
theorem a061 : search 26 25000 false 4096 127926272 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a061
end Kol.Ppm
