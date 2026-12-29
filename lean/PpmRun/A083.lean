import PpmNative

namespace Kol.Ppm
theorem a083 : search 26 25000 false 4096 174063616 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a083
end Kol.Ppm
