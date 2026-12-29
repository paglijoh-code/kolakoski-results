import PpmNative

namespace Kol.Ppm
theorem a070 : search 26 25000 false 4096 146800640 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a070
end Kol.Ppm
