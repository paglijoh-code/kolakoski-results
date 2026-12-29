import PpmNative

namespace Kol.Ppm
theorem a025 : search 26 25000 false 4096 52428800 2 1048576 ≠ 0 :=
  of_part (by native_decide)
#print axioms a025
end Kol.Ppm
