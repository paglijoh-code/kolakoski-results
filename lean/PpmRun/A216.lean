import PpmNative

namespace Kol.Ppm
theorem a216 : search 26 25000 false 4096 452984832 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a216
end Kol.Ppm
