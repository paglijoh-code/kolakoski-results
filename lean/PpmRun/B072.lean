import PpmNative

namespace Kol.Ppm
theorem b072 : search 26 25000 true 4096 150994944 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b072
end Kol.Ppm
