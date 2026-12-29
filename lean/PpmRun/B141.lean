import PpmNative

namespace Kol.Ppm
theorem b141 : search 26 25000 true 4096 295698432 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b141
end Kol.Ppm
