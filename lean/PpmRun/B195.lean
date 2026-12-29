import PpmNative

namespace Kol.Ppm
theorem b195 : search 26 25000 true 4096 408944640 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b195
end Kol.Ppm
