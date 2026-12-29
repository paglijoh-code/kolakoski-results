import PpmNative

namespace Kol.Ppm
theorem a086 : search 26 25000 false 4096 180355072 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a086
end Kol.Ppm
