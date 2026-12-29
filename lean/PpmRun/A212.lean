import PpmNative

namespace Kol.Ppm
theorem a212 : search 26 25000 false 4096 444596224 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a212
end Kol.Ppm
