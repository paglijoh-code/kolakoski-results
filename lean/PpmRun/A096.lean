import PpmNative

namespace Kol.Ppm
theorem a096 : search 26 25000 false 4096 201326592 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a096
end Kol.Ppm
