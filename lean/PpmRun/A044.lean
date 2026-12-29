import PpmNative

namespace Kol.Ppm
theorem a044 : search 26 25000 false 4096 92274688 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a044
end Kol.Ppm
