import PpmNative

namespace Kol.Ppm
theorem b021 : search 26 25000 true 4096 44040192 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b021
end Kol.Ppm
