import PpmNative

namespace Kol.Ppm
theorem a095 : search 26 25000 false 4096 199229440 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a095
end Kol.Ppm
