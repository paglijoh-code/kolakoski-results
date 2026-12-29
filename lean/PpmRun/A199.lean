import PpmNative

namespace Kol.Ppm
theorem a199 : search 26 25000 false 4096 417333248 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a199
end Kol.Ppm
