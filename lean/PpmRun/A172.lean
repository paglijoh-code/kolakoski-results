import PpmNative

namespace Kol.Ppm
theorem a172 : search 26 25000 false 4096 360710144 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a172
end Kol.Ppm
