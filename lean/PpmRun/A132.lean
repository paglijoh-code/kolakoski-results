import PpmNative

namespace Kol.Ppm
theorem a132 : search 26 25000 false 4096 276824064 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a132
end Kol.Ppm
