import PpmNative

namespace Kol.Ppm
theorem a106 : search 26 25000 false 4096 222298112 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a106
end Kol.Ppm
