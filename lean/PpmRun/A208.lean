import PpmNative

namespace Kol.Ppm
theorem a208 : search 26 25000 false 4096 436207616 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a208
end Kol.Ppm
