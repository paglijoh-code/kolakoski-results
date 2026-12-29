import PpmNative

namespace Kol.Ppm
theorem a189 : search 26 25000 false 4096 396361728 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a189
end Kol.Ppm
