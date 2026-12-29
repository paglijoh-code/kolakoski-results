import PpmNative

namespace Kol.Ppm
theorem a071 : search 26 25000 false 4096 148897792 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a071
end Kol.Ppm
