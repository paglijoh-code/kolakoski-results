import PpmNative

namespace Kol.Ppm
theorem a094 : search 26 25000 false 4096 197132288 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a094
end Kol.Ppm
