import PpmNative

namespace Kol.Ppm
theorem a112 : search 26 25000 false 4096 234881024 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a112
end Kol.Ppm
