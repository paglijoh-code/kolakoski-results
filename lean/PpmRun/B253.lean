import PpmNative

namespace Kol.Ppm
theorem b253 : search 26 25000 true 4096 530579456 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms b253
end Kol.Ppm
