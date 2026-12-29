import PpmNative

namespace Kol.Ppm
theorem a204 : search 26 25000 false 4096 427819008 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a204
end Kol.Ppm
