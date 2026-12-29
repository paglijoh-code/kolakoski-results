import PpmNative

namespace Kol.Ppm
theorem a207 : search 26 25000 false 4096 434110464 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a207
end Kol.Ppm
