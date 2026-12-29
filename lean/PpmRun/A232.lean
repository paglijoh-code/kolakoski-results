import PpmNative

namespace Kol.Ppm
theorem a232 : search 26 25000 false 4096 486539264 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a232
end Kol.Ppm
