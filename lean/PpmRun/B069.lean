import PpmNative

namespace Kol.Ppm
theorem b069 : search 26 25000 true 4096 144703488 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b069
end Kol.Ppm
