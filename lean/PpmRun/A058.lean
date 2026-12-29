import PpmNative

namespace Kol.Ppm
theorem a058 : search 26 25000 false 4096 121634816 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a058
end Kol.Ppm
