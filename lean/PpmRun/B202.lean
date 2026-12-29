import PpmNative

namespace Kol.Ppm
theorem b202 : search 26 25000 true 4096 423624704 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b202
end Kol.Ppm
