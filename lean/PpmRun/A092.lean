import PpmNative

namespace Kol.Ppm
theorem a092 : search 26 25000 false 4096 192937984 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a092
end Kol.Ppm
