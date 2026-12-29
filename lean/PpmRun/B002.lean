import PpmNative

namespace Kol.Ppm
theorem b002 : search 26 25000 true 4096 4194304 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b002
end Kol.Ppm
