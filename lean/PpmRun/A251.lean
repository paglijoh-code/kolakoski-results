import PpmNative

namespace Kol.Ppm
theorem a251 : search 26 25000 false 4096 526385152 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a251
end Kol.Ppm
