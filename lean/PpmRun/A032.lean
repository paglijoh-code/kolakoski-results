import PpmNative

namespace Kol.Ppm
theorem a032 : search 26 25000 false 4096 67108864 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a032
end Kol.Ppm
