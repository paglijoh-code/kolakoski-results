import PpmNative

namespace Kol.Ppm
theorem a072 : search 26 25000 false 4096 150994944 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a072
end Kol.Ppm
