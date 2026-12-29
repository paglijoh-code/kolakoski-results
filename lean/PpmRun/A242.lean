import PpmNative

namespace Kol.Ppm
theorem a242 : search 26 25000 false 4096 507510784 8 262144 ≠ 0 :=
  of_part (by native_decide)
#print axioms a242
end Kol.Ppm
