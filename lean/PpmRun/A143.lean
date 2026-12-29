import PpmNative

namespace Kol.Ppm
theorem a143 : search 26 25000 false 4096 299892736 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a143
end Kol.Ppm
