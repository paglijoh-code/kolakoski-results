import PpmNative

namespace Kol.Ppm
theorem a098 : search 26 25000 false 4096 205520896 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a098
end Kol.Ppm
