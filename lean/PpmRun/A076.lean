import PpmNative

namespace Kol.Ppm
theorem a076 : search 26 25000 false 4096 159383552 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a076
end Kol.Ppm
