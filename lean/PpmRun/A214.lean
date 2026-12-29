import PpmNative

namespace Kol.Ppm
theorem a214 : search 26 25000 false 4096 448790528 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a214
end Kol.Ppm
