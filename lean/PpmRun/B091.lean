import PpmNative

namespace Kol.Ppm
theorem b091 : search 26 25000 true 4096 190840832 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b091
end Kol.Ppm
