import PpmNative

namespace Kol.Ppm
theorem a059 : search 26 25000 false 4096 123731968 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a059
end Kol.Ppm
