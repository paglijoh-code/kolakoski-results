import PpmNative

namespace Kol.Ppm
theorem a100 : search 26 25000 false 4096 209715200 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a100
end Kol.Ppm
