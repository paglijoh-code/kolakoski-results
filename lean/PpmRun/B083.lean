import PpmNative

namespace Kol.Ppm
theorem b083 : search 26 25000 true 4096 174063616 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b083
end Kol.Ppm
