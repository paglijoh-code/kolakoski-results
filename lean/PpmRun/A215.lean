import PpmNative

namespace Kol.Ppm
theorem a215 : search 26 25000 false 4096 450887680 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a215
end Kol.Ppm
