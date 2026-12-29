import PpmNative

namespace Kol.Ppm
theorem b076 : search 26 25000 true 4096 159383552 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b076
end Kol.Ppm
