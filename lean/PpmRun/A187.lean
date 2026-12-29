import PpmNative

namespace Kol.Ppm
theorem a187 : search 26 25000 false 4096 392167424 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a187
end Kol.Ppm
