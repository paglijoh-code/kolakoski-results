import PpmNative

namespace Kol.Ppm
theorem b208 : search 26 25000 true 4096 436207616 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b208
end Kol.Ppm
