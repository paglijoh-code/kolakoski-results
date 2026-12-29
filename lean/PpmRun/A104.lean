import PpmNative

namespace Kol.Ppm
theorem a104 : search 26 25000 false 4096 218103808 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a104
end Kol.Ppm
