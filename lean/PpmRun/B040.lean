import PpmNative

namespace Kol.Ppm
theorem b040 : search 26 25000 true 4096 83886080 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b040
end Kol.Ppm
