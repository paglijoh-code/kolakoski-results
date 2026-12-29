import PpmNative

namespace Kol.Ppm
theorem a213 : search 26 25000 false 4096 446693376 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a213
end Kol.Ppm
