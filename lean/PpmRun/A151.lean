import PpmNative

namespace Kol.Ppm
theorem a151 : search 26 25000 false 4096 316669952 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a151
end Kol.Ppm
