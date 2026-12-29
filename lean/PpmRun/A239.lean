import PpmNative

namespace Kol.Ppm
theorem a239 : search 26 25000 false 4096 501219328 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a239
end Kol.Ppm
