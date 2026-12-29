import PpmNative

namespace Kol.Ppm
theorem b073 : search 26 25000 true 4096 153092096 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b073
end Kol.Ppm
