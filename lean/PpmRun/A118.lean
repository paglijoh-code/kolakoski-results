import PpmNative

namespace Kol.Ppm
theorem a118 : search 26 25000 false 4096 247463936 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a118
end Kol.Ppm
