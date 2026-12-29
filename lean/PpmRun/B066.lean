import PpmNative

namespace Kol.Ppm
theorem b066 : search 26 25000 true 4096 138412032 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b066
end Kol.Ppm
