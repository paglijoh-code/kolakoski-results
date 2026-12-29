import PpmNative

namespace Kol.Ppm
theorem a073 : search 26 25000 false 4096 153092096 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a073
end Kol.Ppm
