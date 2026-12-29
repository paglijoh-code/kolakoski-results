import PpmNative

namespace Kol.Ppm
theorem a075 : search 26 25000 false 4096 157286400 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a075
end Kol.Ppm
