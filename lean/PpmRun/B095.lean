import PpmNative

namespace Kol.Ppm
theorem b095 : search 26 25000 true 4096 199229440 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b095
end Kol.Ppm
