import PpmNative

namespace Kol.Ppm
theorem a223 : search 26 25000 false 4096 467664896 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a223
end Kol.Ppm
