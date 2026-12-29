import PpmNative

namespace Kol.Ppm
theorem a082 : search 26 25000 false 4096 171966464 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a082
end Kol.Ppm
