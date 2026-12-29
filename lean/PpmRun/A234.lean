import PpmNative

namespace Kol.Ppm
theorem a234 : search 26 25000 false 4096 490733568 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a234
end Kol.Ppm
