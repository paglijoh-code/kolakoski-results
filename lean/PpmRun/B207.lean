import PpmNative

namespace Kol.Ppm
theorem b207 : search 26 25000 true 4096 434110464 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b207
end Kol.Ppm
