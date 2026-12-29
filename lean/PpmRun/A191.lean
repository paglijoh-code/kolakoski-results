import PpmNative

namespace Kol.Ppm
theorem a191 : search 26 25000 false 4096 400556032 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a191
end Kol.Ppm
