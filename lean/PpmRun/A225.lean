import PpmNative

namespace Kol.Ppm
theorem a225 : search 26 25000 false 4096 471859200 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a225
end Kol.Ppm
