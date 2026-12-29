import PpmNative

namespace Kol.Ppm
theorem a226 : search 26 25000 false 4096 473956352 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a226
end Kol.Ppm
