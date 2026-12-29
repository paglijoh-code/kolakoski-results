import PpmNative

namespace Kol.Ppm
theorem a255 : search 26 25000 false 4096 534773760 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a255
end Kol.Ppm
