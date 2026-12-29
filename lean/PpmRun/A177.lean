import PpmNative

namespace Kol.Ppm
theorem a177 : search 26 25000 false 4096 371195904 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a177
end Kol.Ppm
