import PpmNative

namespace Kol.Ppm
theorem b107 : search 26 25000 true 4096 224395264 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b107
end Kol.Ppm
