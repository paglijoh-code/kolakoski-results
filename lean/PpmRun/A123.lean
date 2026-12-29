import PpmNative

namespace Kol.Ppm
theorem a123 : search 26 25000 false 4096 257949696 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a123
end Kol.Ppm
