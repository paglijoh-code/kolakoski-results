import PpmNative

namespace Kol.Ppm
theorem a097 : search 26 25000 false 4096 203423744 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a097
end Kol.Ppm
