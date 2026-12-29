import PpmNative

namespace Kol.Ppm
theorem a040 : search 26 25000 false 4096 83886080 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a040
end Kol.Ppm
