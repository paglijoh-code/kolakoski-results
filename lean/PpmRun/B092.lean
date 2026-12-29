import PpmNative

namespace Kol.Ppm
theorem b092 : search 26 25000 true 4096 192937984 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms b092
end Kol.Ppm
