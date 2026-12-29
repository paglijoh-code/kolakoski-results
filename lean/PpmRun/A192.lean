import PpmNative

namespace Kol.Ppm
theorem a192 : search 26 25000 false 4096 402653184 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a192
end Kol.Ppm
