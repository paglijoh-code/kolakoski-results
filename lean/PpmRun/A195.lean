import PpmNative

namespace Kol.Ppm
theorem a195 : search 26 25000 false 4096 408944640 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a195
end Kol.Ppm
