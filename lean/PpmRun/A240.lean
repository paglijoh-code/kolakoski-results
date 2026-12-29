import PpmNative

namespace Kol.Ppm
theorem a240 : search 26 25000 false 4096 503316480 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a240
end Kol.Ppm
