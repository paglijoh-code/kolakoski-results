import PpmNative

namespace Kol.Ppm
theorem a198 : search 26 25000 false 4096 415236096 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a198
end Kol.Ppm
