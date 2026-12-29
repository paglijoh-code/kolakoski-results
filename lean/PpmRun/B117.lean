import PpmNative

namespace Kol.Ppm
theorem b117 : search 26 25000 true 4096 245366784 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b117
end Kol.Ppm
