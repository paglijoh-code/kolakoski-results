import PpmNative

namespace Kol.Ppm
theorem a196 : search 26 25000 false 4096 411041792 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a196
end Kol.Ppm
