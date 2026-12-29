import PpmNative

namespace Kol.Ppm
theorem b097 : search 26 25000 true 4096 203423744 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b097
end Kol.Ppm
