import PpmNative

namespace Kol.Ppm
theorem a039 : search 26 25000 false 4096 81788928 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a039
end Kol.Ppm
