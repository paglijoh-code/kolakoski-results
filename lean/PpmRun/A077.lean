import PpmNative

namespace Kol.Ppm
theorem a077 : search 26 25000 false 4096 161480704 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a077
end Kol.Ppm
