import PpmNative

namespace Kol.Ppm
theorem b074 : search 26 25000 true 4096 155189248 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms b074
end Kol.Ppm
