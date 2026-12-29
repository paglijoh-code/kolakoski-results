import PpmNative

namespace Kol.Ppm
theorem a074 : search 26 25000 false 4096 155189248 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a074
end Kol.Ppm
