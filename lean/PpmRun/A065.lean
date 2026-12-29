import PpmNative

namespace Kol.Ppm
theorem a065 : search 26 25000 false 4096 136314880 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a065
end Kol.Ppm
