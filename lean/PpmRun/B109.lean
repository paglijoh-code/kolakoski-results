import PpmNative

namespace Kol.Ppm
theorem b109 : search 26 25000 true 4096 228589568 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b109
end Kol.Ppm
