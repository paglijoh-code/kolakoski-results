import PpmNative

namespace Kol.Ppm
theorem a111 : search 26 25000 false 4096 232783872 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a111
end Kol.Ppm
