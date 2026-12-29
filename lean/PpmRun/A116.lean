import PpmNative

namespace Kol.Ppm
theorem a116 : search 26 25000 false 4096 243269632 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a116
end Kol.Ppm
